//! The stages that fill what a statement left open, one driver for
//! all of them (`stages`, `staged`): the search for tokens (`token`),
//! the value of a type of one value, the table of instances, a
//! hypothesis in scope (`Hypotheses`), the decisions of proofs and the
//! default, each in its order (`Stage`). What woke of this crate is
//! taken up here (`drain`): the stages run again for what they kept
//! waiting (`woken`), and a comparison or a kind by `luminus_checker_asking`, `woken.rs`; a
//! walk is left to the walk (`luminus_checker`, `steps.rs`).
//!
//! A stage decides an unknown only in the scope it was made in
//! (`luminus_checker_asking`, `unify.rs`, `in_own_scope`). A value stage reads what it may fill from the
//! class of the unknown's type (`ValueOpen`), never from the role it was
//! made with.
//!
//! Time: the stages of each unknown, each once, beside what each
//! solution wakes.

use crate::view::Tokens;
use luminus_checker_asking::instances::ByStages;
use luminus_checker_asking::unify::{
    AtLast, Own, Since, answered_by_search, at_an_end, candidates, compare, in_own_scope,
    owed_at_last,
};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_search::driver::{Decision, When};
use luminus_checker_search::view::HoldsSearching;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::{Stop, Stopping, Tried};
use luminus_checker_state::unknowns::{Purpose, TakenUpBy, Waiting, Waits};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Place;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Held, Value, Wrong};
use value_open::ValueOpen;

/// Takes up a step of this crate or below that woke: the stages again
/// for an unknown they kept waiting, or a step of the askers
/// (`luminus_checker_asking`, `woken.rs`, `taken_up`).
pub fn taken_up(check: &mut Tokens<'_, '_>, kept: u32) -> Stopping<()> {
    let Waits::Stages { unknown, ended } =
        luminus_checker_state::checker::step(check.checker, kept).what
    else {
        return luminus_checker_asking::woken::taken_up(&mut check.asking(), kept);
    };
    luminus_checker_state::checker::unknowns(check.checker).mark_answered(kept);
    check.nested(|check| woken(check, unknown, ended))
}

/// Takes up what woke of this crate and below, until nothing is
/// (`drain_since`).
fn drain(check: &mut Tokens<'_, '_>) -> Stopping<()> {
    drain_since(check, 0)
}

/// Takes up what woke of this crate and below since `mark`, and what
/// that wakes, as `luminus_checker_asking`, `woken.rs` does its own (`drain_since`): a walk
/// woken is left to the walk. O(the steps taken up) beside what each
/// costs.
fn drain_since(check: &mut Tokens<'_, '_>, mark: usize) -> Stopping<()> {
    let woken = check.checker.rules.limits().tuning.woken;
    if luminus_checker_state::checker::unknowns(check.checker).holds_woken(woken) {
        return Ok(());
    }
    while let Some(kept) =
        luminus_checker_state::unknowns::next_ready(check.checker, mark, woken, TakenUpBy::Tokens)
    {
        taken_up(check, kept)?;
    }
    Ok(())
}

/// A part ends where it meets its type (`checked.rs`, `checked`):
/// what its meeting woke of this crate and below since `mark` is taken
/// up, held or not, as at the end of a statement.
pub(crate) fn part_ends(check: &mut Tokens<'_, '_>, mark: usize) -> Stopping<()> {
    at_an_end(check, |check| drain_since(check, mark))
}

/// Runs the stages again for an unknown a stage kept waiting, now that
/// what it waited on woke (`taken_up`).
fn woken(check: &mut Tokens<'_, '_>, unknown: Unknown, ended: bool) -> Stopping<()> {
    let ending = match ended {
        true => Ending::Taken,
        false => Ending::Woken,
    };
    stages(check, &Over::one(unknown.index()), ending)
}

/// The one driver of the stages: each unknown of `over` that is open is
/// offered each stage of the list in order, until one answers for it or
/// keeps it waiting. Every unknown is offered a stage before any is
/// offered the next, so every default comes after every other stage of
/// the unknowns around it: a decider that reads an unknown a default
/// fixes waits and is woken by it, as Rust's fallbacks run only once no
/// obligation can be selected. An unknown a stage makes is offered the
/// list once those before it are through. A stage that waits is kept
/// here, on the unknown it waits on (`Waits::Stages`), and a wake runs
/// the list again for it. Where a statement ends, an unknown no stage
/// answered that the program needs a value of, or a token, is an error.
/// Time: the stages of each unknown, each once.
// tidy(waits stop_waits): the one keeper of a stage that waits: kept on the unknown it waits on,
// and run again once it is solved
pub fn stages(check: &mut Tokens<'_, '_>, over: &Over, ending: Ending) -> Stopping<()> {
    let mut begin = 0;
    loop {
        let end = over.count(check.checker);
        if begin >= end {
            return Ok(());
        }
        let mut answered = vec![false; end - begin];
        for stage in STAGES {
            for n in begin..end {
                if answered[n - begin] {
                    continue;
                }
                let Some(index) = over.index(check.checker, n) else {
                    continue;
                };
                let Some(open) = Open::at(check, index)? else {
                    continue;
                };
                if !takes(ending, stage, &open.role) {
                    continue;
                }
                // The one keeper of a stage that waits: it is kept on the
                // unknown it waits on, and the list runs again for it once
                // that is solved.
                let said = check.checker.said.said().len();
                match staged(check, stage, &open, ending) {
                    // What a stage fails to fill where a part of the
                    // definition failed may rest on that part: what it
                    // said is withdrawn where the statement ends
                    // (`a_part_failed`).
                    Err(Stop::Reported)
                        if luminus_checker_state::unknowns::failed_before(
                            check.checker,
                            said,
                            luminus_checker_state::unknowns::Asked::WherePathsMeet,
                        ) =>
                    {
                        check.checker.said.rests_since(said);
                        return Err(Stop::Reported);
                    }
                    Ok(Staged::Solved) => {
                        answered[n - begin] = true;
                        drain(check)?;
                    }
                    Err(Stop::Waits(on)) => {
                        answered[n - begin] = true;
                        // One that waits on itself is asked again when
                        // the definition ends.
                        if on != open.unknown {
                            let place = open.place;
                            luminus_checker_state::checker::unknowns(check.checker).wait_new(
                                on,
                                Waiting::new(
                                    Waits::Stages {
                                        unknown: open.unknown,
                                        ended: ending.ended(),
                                    },
                                    place,
                                ),
                            );
                        }
                    }
                    Ok(Staged::NotMine) => {}
                    Err(stop) => return Err(stop),
                }
            }
        }
        if ending == Ending::Statement {
            for n in begin..end {
                if !answered[n - begin]
                    && let Some(index) = over.index(check.checker, n)
                {
                    unanswered(check, index)?;
                }
            }
        }
        begin = end;
    }
}

/// A stage asked of an unknown that is open.
// tidy(decides in_own_scope): the stages of the driver: a hypothesis and the deciders
// tidy(waits stop_waits): the wait of a stage passed past its blame, to the driver of stages that
// keeps it
// tidy(decides by_stages): the one maker: a stage asked by the driver of stages
// tidy(decides answered_by_search): the stage of the search takes only what it answers
fn staged(
    check: &mut Tokens<'_, '_>,
    stage: Stage,
    open: &Open,
    ending: Ending,
) -> Stopping<Staged> {
    let by = ByStages(());
    Ok(match stage {
        // A token of a type not known yet waits for it, and so does one
        // no token answers whose type holds an unknown: the environment
        // the statement's lambda closes may fix it (`luminus_checker`, `environment.rs`).
        Stage::Token if matches!(open.role, Purpose::Token { mark, .. } if !answered_by_search(&mut check.asking(), mark, open.type_)?) => {
            Staged::NotMine
        }
        Stage::Token if matches!(open.role, Purpose::Token { .. }) => {
            // A binder is a request only once its type is a token's
            // (`language/tokens.md`, Where the search runs): one whose
            // class is still not known waits for what it is stuck on.
            let Purpose::Token { mark, .. } = open.role else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            // One declared `tracked` is a request once the head of its type
            // is known: its arguments that hold an unknown or a binder the
            // call leaves out are open, found by unifying the request with
            // the candidate (The search). It waits only where the head is
            // not known, as `state: A.State(instance)` before the default
            // of `A` comes in.
            let declared = mark == Some(luminus_rules::terms::Class::Tracked);
            let unknown_class = !declared
                && matches!(
                    check
                        .checker
                        .rules
                        .converting()
                        .held(mark, open.type_, luminus_rules::Held::Linear)
                        .decided(),
                    Err(Stop::Waits(_))
                )
                && !luminus_checker_asking::unify::is_fact(&mut check.asking(), open.type_)?;
            let waits = luminus_checker_state::checker::waits;
            match check.checker.rules.converting().waits_on(open.type_)? {
                Some(on) => return Err(waits(on)),
                None if unknown_class => {
                    match check
                        .checker
                        .rules
                        .converting()
                        .unknown_read(open.type_, &[])?
                    {
                        Some(on) if on != open.unknown => return Err(waits(on)),
                        _ => Staged::NotMine,
                    }
                }
                None => match token(check, open, ending)? {
                    Staged::NotMine => {
                        match check
                            .checker
                            .rules
                            .converting()
                            .unknown_read(open.type_, &[])?
                        {
                            Some(on) if on != open.unknown => return Err(waits(on)),
                            _ => Staged::NotMine,
                        }
                    }
                    staged @ Staged::Solved => staged,
                },
            }
        }
        Stage::Token => token(check, open, ending)?,
        Stage::OneValue => match ValueOpen::of(check, open)? {
            Some(open) => one_value(check, open)?.into(),
            None => Staged::NotMine,
        },
        Stage::Table => match ValueOpen::of(check, open)? {
            Some(open) => from_table(check, &by, open)?.into(),
            None => Staged::NotMine,
        },
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every stop but a wait is handed to `blame`, which names each"
        )]
        Stage::Hypothesis => in_own_scope(check, open.unknown, |check, own| {
            hypothesis(check, &by, own, open.type_, open.place)
        })
        .map_err(Stop::from)
        .and_then(|found| found)
        .map_err(|stop| match stop {
            Stop::Waits(on) => luminus_checker_state::checker::waits(on),
            stop => blame(check.checker, stop, open.place),
        })?
        .into(),
        Stage::Deciders => {
            let when = ending.when();
            match in_own_scope(check, open.unknown, |check, own| {
                luminus_checker_search::driver::decide(
                    &mut check.searching(),
                    &by,
                    own,
                    open.type_,
                    open.place,
                    when,
                )
            })?? {
                Decision::Solved => Staged::Solved,
                Decision::Open => Staged::NotMine,
            }
        }
        Stage::Default => match ValueOpen::of(check, open)? {
            Some(open) => {
                default(check, open)?;
                Staged::Solved
            }
            None => Staged::NotMine,
        },
    })
}

/// The stage of the search: a token that waited where its call ended,
/// found where it stands, with no move (`luminus_checker_tokens`); or the unknown it
/// waits on, where a request that waits holds what answers it or the
/// deciders cannot compare its part yet (`waiting.rs`). Taken up
/// where what it waited on is solved, or where the definition ends, it
/// answers or waits on, and says nothing where nothing answers: a part
/// that waited on its type, as a lambda's environment, is answered by
/// that part (`luminus_checker`, `environment.rs`), and what is left is said where the
/// definition ends.
///
/// A request whose moves have a place (`waiting.rs`, `left_to_a_default`)
/// is the token the place gives: a token that answers it as it stands
/// fixes first what its type leaves open, the binder whose default is not
/// given among it; where none or several do, the default fixes it after
/// (`language/tokens.md`, Where the search runs). Its moves are written
/// in the place once that binder is fixed, by whichever.
// tidy(decides typing_resumed): a token the search found for a binder a call left out, used where
// the binder was marked
// tidy(decides in_own_scope): the stage of the search for a token
// tidy(decides type_of_waiting): the type of a token found
// tidy(waits stop_waits): the wait of the stage of the search passed past its blame, to the driver
// of stages that keeps it, and a request taken up that still waits kept again
// tidy(drops_error): a token as it stands only fixes the binder a request whose moves have a place
// waits on: where none answers, several do, or the answer waits, it fixes nothing, and the request
// is answered with its moves once the binder is fixed
fn token(check: &mut Tokens<'_, '_>, open: &Open, ending: Ending) -> Stopping<Staged> {
    let Purpose::Token { later, moves, .. } = &open.role else {
        return Ok(Staged::NotMine);
    };
    let moves = *moves;
    let (unknown, type_, at) = (open.unknown, open.type_, open.place);
    // The token is found, and used where its binder stood, in the scope
    // the unknown was made in, under the refinement it was made under:
    // the search writes in front of the statement the walk stands in.
    let found = in_own_scope(check, unknown, |check, _| {
        let Some(node) = check.checker.here.node_in_work(at) else {
            return Ok::<_, luminus_checker_state::checker::Stop>(Staged::NotMine);
        };
        // The search reads the path to where the request stood.
        // Taken up once what it waited on is solved, the search says
        // nothing where nothing answers: a part that waited on its type,
        // as a lambda's environment, answers it (`luminus_checker`, `environment.rs`), and
        // what is left is said where the definition ends.
        // The token of the place of its moves, in scope where the request
        // was made, is no candidate of it.
        let aside = match moves {
            Some(place) => vec![crate::moves::held_local(
                &mut check.checker.rules,
                place.token,
            )?],
            None => Vec::new(),
        };
        let standing = luminus_checker_state::path_index::StandingAt(match moves {
            Some(place) => place.stands_at,
            None => later.stands_at(),
        });
        let settled = luminus_structures::setting::with(check, standing, |check| {
            match ending {
                // A token as it stands only fixes what the type of a
                // request whose moves have a place leaves open: none, or
                // several, or one that waits, fix nothing.
                _ if moves.is_some() => luminus_checker_state::checker::attempt(check, |check| {
                    Ok(
                        match crate::search::answer_at_end(check, node, type_, &aside) {
                            Ok(Some(settled)) => {
                                luminus_checker_state::checker::Tried::Kept(settled)
                            }
                            Ok(None) | Err(_) => luminus_checker_state::checker::Tried::GivenUp(()),
                        },
                    )
                })
                .map(|tried| match tried {
                    luminus_checker_state::checker::Tried::Kept(settled) => Some(settled),
                    luminus_checker_state::checker::Tried::GivenUp(()) => None,
                }),
                Ending::Statement => crate::search::answer_at_end(check, node, type_, &[]),
                Ending::Scope
                | Ending::Stands
                | Ending::Woken
                | Ending::Taken
                | Ending::Definition => {
                    luminus_checker_state::checker::attempt(check, |check| {
                        Ok(
                            match crate::search::answer_at_end(check, node, type_, &[]) {
                                Ok(Some(settled)) => {
                                    luminus_checker_state::checker::Tried::Kept(settled)
                                }
                                // It still waits: kept again (`stages`).
                                Err(wait @ Stop::Waits(_)) => return Err(wait),
                                Ok(None) | Err(_) => {
                                    luminus_checker_state::checker::Tried::GivenUp(())
                                }
                            },
                        )
                    })
                    .map(|tried| match tried {
                        luminus_checker_state::checker::Tried::Kept(settled) => Some(settled),
                        luminus_checker_state::checker::Tried::GivenUp(()) => None,
                    })
                }
            }
        });
        let settled = settled?;
        if let Some(place) = moves {
            if let Some(settled) = settled {
                fixed_by(check, settled, type_)?;
            }
            let first = place.token;
            let value = Value::Local(first);
            let held = check.checker.rules.local_type(first);
            return used_at_binder(
                check,
                (unknown, later),
                (value, held, type_),
                Some((first, Vec::new())),
            );
        }
        let Some(settled) = settled else {
            // A tuple of tokens, as the type of an environment, is built
            // where the request stood, each field found as a binder left
            // out is, as the search of a call builds it, where its
            // statement ends.
            if ending != Ending::Statement || !crate::search::opened::buildable(check, type_)? {
                return Ok(Staged::NotMine);
            }
            let expected = check.typing().as_type(type_)?;
            let (built, gave) =
                luminus_rules::Typing::resumed(check, later.clone(), (), |check, ()| {
                    crate::call::called::built(check, node, expected)?
                        .ok_or_else(|| crate::call::called::no_value(check, node))
                })?;
            // A value built of constructors calls nothing.
            check
                .checker
                .rules
                .counting()
                .given_nowhere(gave, luminus_rules::Nowhere::Term)?;
            let fitted = check
                .checker
                .rules
                .writing()
                .fill_unknown(unknown, built?)?;
            luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at)?;
            return Ok(Staged::Solved);
        };
        let (value, path) = match settled {
            crate::search::AnswerAtEnd::Token(local, path) => {
                let mut value = Value::Local(local);
                for &field in &path {
                    value = check.typing().field_of(value, field)?;
                }
                (value, Some((local, path)))
            }
            crate::search::AnswerAtEnd::Fact(value) => (value, None),
            crate::search::AnswerAtEnd::Refuted => {
                return luminus_checker_search::driver::contradicted(
                    &mut check.searching(),
                    unknown,
                    type_,
                    at,
                )
                .map(Staged::from);
            }
        };
        let held = match check.checker.rules.converting().type_of_waiting(value)? {
            Some(held) => held,
            None => match path {
                Some((local, _)) => check.checker.rules.local_type(local),
                None => return Err(luminus_rules::Wrong::malformed().into()),
            },
        };
        used_at_binder(check, (unknown, later), (value, held, type_), path)
    });
    let stop = match found.map_err(Stop::from).and_then(|found| found) {
        Ok(staged) => return Ok(staged),
        Err(stop) => stop,
    };
    // A wait passes the blame of the stage, to the driver that keeps it.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every stop but a wait is handed to `blame`, which names each"
    )]
    let blamed = match stop {
        Stop::Waits(on) => luminus_checker_state::checker::waits(on),
        stop => blame(check.checker, stop, at),
    };
    Err(blamed)
}

/// What a token that answers a request as it stands fixes of what its
/// type leaves open: its type unified with the request's, where they fit.
/// No token is taken. O(the comparison).
// tidy(decides unify_fit): the fit of a token that answers as it stands a request whose moves have
// a place, which fixes what it leaves open, the binder whose default it waits on
// tidy(decides type_of_waiting): the type of a token found as it stands, which fixes what a request
// whose moves have a place leaves open
fn fixed_by(
    check: &mut Tokens<'_, '_>,
    settled: crate::search::AnswerAtEnd,
    type_: Value,
) -> Stopping<()> {
    let held = match settled {
        crate::search::AnswerAtEnd::Token(local, path) => {
            let mut value = Value::Local(local);
            for &field in &path {
                value = check.typing().field_of(value, field)?;
            }
            match check.checker.rules.converting().type_of_waiting(value)? {
                Some(held) => held,
                None => check.checker.rules.local_type(local),
            }
        }
        crate::search::AnswerAtEnd::Fact(value) => {
            match check.checker.rules.converting().type_of_waiting(value)? {
                Some(held) => held,
                None => return Ok(()),
            }
        }
        crate::search::AnswerAtEnd::Refuted => return Ok(()),
    };
    luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match luminus_checker_asking::unify::fit(&mut check.asking(), held, type_)
                .refused_as_none()?
                .is_some()
            {
                true => luminus_checker_state::checker::Tried::Kept(()),
                false => luminus_checker_state::checker::Tried::GivenUp(()),
            },
        )
    })?;
    Ok(())
}

/// A request solved to `value`, of the type `held`, where it fits the
/// type asked: a token read along `path` of a local is used where the
/// binder stood, a fact is copied. Not its own where they do not fit.
// tidy(decides typing_resumed): a token the search found for a binder a call left out, used where
// the binder was marked
// tidy(decides unify_fit): the fit of the token found for a request that waited, which solves its
// open arguments before the token stands for it
fn used_at_binder(
    check: &mut Tokens<'_, '_>,
    (unknown, later): (Unknown, &luminus_rules::Later),
    (value, held, type_): (Value, Value, Value),
    path: Option<(luminus_rules::Local, Vec<u32>)>,
) -> Stopping<Staged> {
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match luminus_checker_asking::unify::fit(&mut check.asking(), held, type_)
                .refused_as_none()?
                .is_some()
                && check
                    .checker
                    .rules
                    .writing()
                    .solve_to(unknown, value, None)?
                    .refused_as_none()?
                    .is_some()
            {
                true => luminus_checker_state::checker::Tried::Kept(()),
                false => luminus_checker_state::checker::Tried::GivenUp(()),
            },
        )
    })?;
    if let luminus_checker_state::checker::Tried::GivenUp(()) = tried {
        return Ok(Staged::NotMine);
    }
    // A token is used where its binder stood; a fact is copied.
    let Some((local, path)) = path else {
        return Ok(Staged::Solved);
    };
    let (used, gave) = luminus_rules::Typing::resumed(check, later.clone(), (), |check, ()| {
        let subjects: Vec<luminus_rules::Subject> = path
            .iter()
            .map(|_| check.checker.rules.counting().subject())
            .collect();
        let mut part = check.typing().variable(luminus_rules::Fresh::NEW, local)?;
        for (field, subject) in path.into_iter().zip(subjects.into_iter().rev()) {
            let whole = crate::call::checked::inferred_here(&mut check.checker.rules, part)?;
            part = check
                .typing()
                .projection(luminus_rules::Fresh::NEW, whole, &subject, field)?;
        }
        Ok::<_, luminus_checker_state::checker::Stop>(part)
    })?;
    // A token or a fact read along fields calls nothing.
    check
        .checker
        .rules
        .counting()
        .given_nowhere(gave, luminus_rules::Nowhere::Term)?;
    drop(used?);
    Ok(Staged::Solved)
}

/// Fills an unknown with a hypothesis in scope, where its type is one
/// that is looked for there: a fact by the search (`facts.rs`);
/// a proposition that holds no unknown by the innermost variable, or
/// field of a record or of a tuple in scope, whose type converts with
/// it, any proof saying the same (`language/syntax.md`, A proposition
/// left out). The cost is that of `Hypotheses`.
fn hypothesis(
    check: &mut Tokens<'_, '_>,
    _: &ByStages,
    own: &Own,
    type_: Value,
    at: Place,
) -> Stopping<bool> {
    let unknown = own.unknown();
    if luminus_checker_asking::unify::is_fact(&mut check.asking(), type_)? {
        return crate::search::facts::fact(check, own, type_, at);
    }
    if check
        .checker
        .rules
        .converting()
        .found_in_scope(type_)
        .refused_as_none()?
        != Some(true)
    {
        return Ok(false);
    }
    for (value, held) in candidates(&mut check.asking(), own, type_)? {
        if check.asking().converts_where_it_stands(held, type_)?
            && check
                .checker
                .rules
                .writing()
                .solve_to(unknown, value, None)?
                .refused_as_none()?
                .is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The propositions of a statement whose types hold an unknown, which no
/// stage answered: at the end of the statement, after the tokens, the
/// hypotheses that unify with each answer it in order, the innermost
/// first, and the one taken fixes the unknown. Where a later proposition
/// is then left with no answer, the next is tried (`language/syntax.md`,
/// A proposition left out). One that no hypothesis answers, with no
/// choice before it to take back, is left to the stages after this one,
/// which decide it once the others fixed what it reads, and what stays
/// open is said where the definition ends. Every choice is a variable in
/// scope, erased, so none changes what runs.
/// Time: the product of the hypotheses that unify with each, at worst,
/// each tried by one comparison; one where the first choices answer.
// tidy(waits stop_waits): a proposition whose type waits where the statement ends stays open, and
// is said where the definition ends (`language/syntax.md`, A proposition left out)
// tidy(decides in_own_scope): the same stage, choosing which propositions it answers
pub fn propositions_with_unknowns(check: &mut Tokens<'_, '_>, over: &Over) -> Stopping<()> {
    let mut open = Vec::new();
    let mut next = 0;
    while let Some(index) = over.index(check.checker, next) {
        next += 1;
        let entry = luminus_checker_state::checker::unknowns(check.checker)
            .at(index)
            .clone();
        if check.checker.rules.entry_given_up(entry.unknown)
            || !matches!(
                entry.role,
                Purpose::Binder { default: None, .. } | Purpose::Hole
            )
            || check
                .checker
                .rules
                .writer()
                .solution(entry.unknown)
                .is_some()
        {
            continue;
        }
        let unknown = entry.unknown;
        let type_ = check
            .checker
            .rules
            .converting()
            .entry_type(unknown)
            .ok_or(Wrong::malformed())?;
        // A fact is the search's: it unified its open arguments with
        // each fact in scope when the statement ended.
        // One whose type waits where the statement ends stays open, and
        // is said where the definition ends.
        let asked = in_own_scope(check, unknown, |check, _| {
            Ok::<_, Stop>(
                check
                    .checker
                    .rules
                    .converting()
                    .found_in_scope(type_)
                    .refused_as_none()?
                    == Some(true)
                    && !luminus_checker_asking::unify::is_fact(&mut check.asking(), type_)?,
            )
        })?;
        match asked {
            Ok(true) => open.push((unknown, type_)),
            Ok(false) | Err(Stop::Waits(_)) => {}
            Err(stop) => return Err(stop),
        }
    }
    if !open.is_empty() {
        answer_all(check, &open)?;
    }
    Ok(())
}

/// Answers each of `open` in order by the hypotheses that unify with it,
/// innermost first: whether every one is answered or left. A choice that
/// leaves a later one with no answer is given up with what it solved, and
/// the next is tried; one with no answer and no choice before it to take
/// back is left open. The choices made are a stack of their own, one for each
/// proposition, so the depth is no nesting.
// tidy(waits stop_waits): a choice of a hypothesis that waits where the statement ends answers
// nothing: the next is tried, and what stays open is said where the definition ends
// (`language/syntax.md`, A proposition left out)
// tidy(decides unify_fit): a fit tried and given up: whether a hypothesis answers a proposition
// whose type holds an unknown, the next tried where a later one is left with none
// tidy(decides in_own_scope): the stage that answers the propositions with unknowns together
fn answer_all<'s>(check: &mut Tokens<'_, 's>, open: &[(Unknown, Value)]) -> Stopping<bool> {
    // For each proposition answered so far: what may answer it, the next
    // of those to try, and whether the one taken holds an attempt open.
    struct Choice {
        found: Vec<(Value, Value)>,
        next: usize,
        tried: bool,
    }
    let answered = luminus_checker_state::checker::attempts(check, |check| {
        let mut choices: Vec<Choice> = Vec::with_capacity(open.len());
        loop {
            let at = choices.len();
            if at == open.len() {
                return Ok(Tried::Kept(()));
            }
            let (unknown, type_) = open[at];
            if check.checker.rules.writer().solution(unknown).is_some() {
                choices.push(Choice {
                    found: Vec::new(),
                    next: 0,
                    tried: false,
                });
                continue;
            }
            let found = in_own_scope(&mut **check, unknown, |check, own| {
                candidates(&mut check.asking(), own, type_)
            })??;
            choices.push(Choice {
                found,
                next: 0,
                tried: false,
            });
            // Take the next choice that fits at the top, giving up the
            // choices below it that have none left.
            loop {
                let Some(top) = choices.last_mut() else {
                    return Ok(Tried::GivenUp(()));
                };
                if std::mem::take(&mut top.tried) {
                    check.give_up_last();
                }
                let (unknown, type_) = open[choices.len() - 1];
                let below = choices.len() - 1;
                let top = choices.last_mut().ok_or(Wrong::malformed())?;
                let Some(&(value, held)) = top.found.get(top.next) else {
                    // A proposition no hypothesis answers, with no choice
                    // before it to take back, is not answered here: it is
                    // left to the stages after this one, which decide it
                    // once the others fixed what it reads.
                    if !choices[..below].iter().any(|choice| choice.tried) {
                        let top = choices.last_mut().ok_or(Wrong::malformed())?;
                        top.found.clear();
                        top.next = 0;
                        break;
                    }
                    choices.pop();
                    continue;
                };
                top.next += 1;
                check.begin();
                // A choice a rule refuses, or whose wakes refuse, is given
                // up, and so is one that waits where the statement ends:
                // the next is tried, and what stays open is said where the
                // definition ends.
                let fits = in_own_scope(&mut **check, unknown, |check, _| {
                    Ok::<_, Stop>(
                        luminus_checker_asking::unify::fit(&mut check.asking(), held, type_)
                            .refused_as_none()?
                            .is_some()
                            && check
                                .checker
                                .rules
                                .writing()
                                .solve_to(unknown, value, None)?
                                .refused_as_none()?
                                .is_some(),
                    )
                })
                .map_err(Stop::from)
                .and_then(|fits| fits)
                .and_then(|fits| match fits {
                    true => Ok(drain(check).refused_as_none()?.is_some()),
                    false => Ok(false),
                });
                match fits {
                    Ok(true) => {
                        choices.last_mut().ok_or(Wrong::malformed())?.tried = true;
                        break;
                    }
                    Ok(false) | Err(Stop::Waits(_)) => check.give_up_last(),
                    Err(stop) => {
                        check.give_up_last();
                        return Err(stop);
                    }
                }
            }
        }
    })?;
    Ok(matches!(answered, Tried::Kept(())))
}

/// Walks `walk`, a part written under binders that close before its
/// statement ends, and then runs the stages that read the scope over
/// the unknowns it made (`Ending::Scope`): a hypothesis among those
/// binders answers while they are in scope. The unknowns stay for the
/// end of their statement. A walk that stops is not ended: its statement
/// fails, and nothing more of it is asked, as where a statement ends
/// (`luminus_checker`, `ends.rs`, `settled`). The one end of the
/// hypotheses of a part: where it begins and where it ends are not
/// written apart. O(the unknowns the part made) for each stage, beside
/// `walk` and what each solution wakes.
pub fn settled_in_scope<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    walk: impl FnOnce(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    let since = Since::begin(check.asking().checker);
    let walked = walk(check)?;
    settle_hypotheses(&mut check.tokens(), since)?;
    Ok(walked)
}

/// Runs the stages that read the scope over the unknowns made since
/// `since` (`settled_in_scope`).
fn settle_hypotheses(check: &mut Tokens<'_, '_>, since: Since) -> Stopping<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, &Over::unsettled(since.unknowns), Ending::Scope)
    })
}

/// Runs the stages that read the scope over one unknown, where the walk
/// stands (`Ending::Stands`): a proposition a call leaves out whose type
/// holds no unknown, answered by a hypothesis in scope or a decider
/// before the tokens of its statement are searched (`language/syntax.md`,
/// A proposition left out). One that no stage answers stays for the end
/// of its statement, which says why.
pub(crate) fn answered_where_it_stands(
    check: &mut Tokens<'_, '_>,
    unknown: Unknown,
) -> Stopping<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, &Over::one(unknown.index()), Ending::Stands)
    })
}

/// Asks at last the comparisons kept at these places that still wait:
/// two calls of one definition whose opened forms wait on an unknown are
/// compared by their arguments, which may solve it. The end of a
/// definition asks every one, and a difference is refused there
/// (`blames`); a binding by a pattern asks those its value's type waits
/// on (`pattern_asks`) and leaves a difference to the end.
pub fn ask_at_last(check: &mut Tokens<'_, '_>, kept: Vec<usize>, blames: bool) -> Stopping<()> {
    for kept in kept {
        let waiting = luminus_checker_state::checker::step(check.checker, kept as u32);
        let Waits::Owed(owed, asked) = waiting.what else {
            continue;
        };
        let place = waiting.place;
        let asked =
            luminus_checker_state::checker::CheckAsked(asked.map(|section| (place, section)));
        let comparison = owed.comparison();
        let (found, expected) = (comparison.found(), comparison.expected());
        // Kept where the rules discharge it; what any other answer did is
        // taken back.
        // An answer given up leaves what it waits on, or that the two are
        // apart, and none of its values.
        let tried = luminus_rules::Typing::where_asked(check, &comparison, |check| {
            luminus_checker_state::checker::attempt(check, |check| {
                Ok(match owed_at_last(&mut check.asking(), owed) {
                    Ok(AtLast::Discharged) => luminus_checker_state::checker::Tried::Kept(()),
                    Ok(other) => luminus_checker_state::checker::Tried::GivenUp(Ok(other)),
                    Err(wrong) => luminus_checker_state::checker::Tried::GivenUp(Err(wrong)),
                })
            })
        })?;
        let compared = match tried? {
            luminus_checker_state::checker::Tried::Kept(()) => Ok(AtLast::Discharged),
            luminus_checker_state::checker::Tried::GivenUp(other) => other,
        };
        match compared {
            Ok(AtLast::Discharged) => {
                luminus_checker_state::checker::unknowns(check.checker).mark_answered(kept as u32);
                drain(check)?;
            }
            Ok(AtLast::Waits(on)) => {
                // A value the end of the block decides is compared then.
                // Only a comparison waits for it: a step of the walk that
                // reads it is forced below. The call it stands for is of
                // a member of this block, whose cycle reaches the body in
                // work, so it does not unfold in this statement
                // (`language/syntax.md`, When a definition unfolds), and
                // the step would not go on with the call in its place
                // either; two such calls are one where a comparison
                // meets them, which is why a comparison is kept.
                if blames && on.is_some_and(|on| check.asking.is_late(on)) {
                    let unknowns = luminus_checker_state::checker::unknowns(check.checker);
                    unknowns.mark_answered(kept as u32);
                    check.asking().asking.compared_late(
                        luminus_checker_state::checker::LateComparison { owed, place },
                    );
                }
            }
            Ok(AtLast::Apart) if !blames => {}
            Ok(AtLast::Apart) => {
                let error = luminus_structures::setting::with(check, asked, |check| {
                    luminus_rules::Typing::where_asked(check, &comparison, |check| {
                        luminus_checker_report::blame::mismatch(
                            check.checker,
                            found,
                            expected,
                            place,
                        )
                    })
                })?;
                return Err(error);
            }
            Err(wrong) => {
                return Err(blame(check.checker, wrong.into(), place));
            }
        }
    }
    Ok(())
}

/// A place the text names where what a step reads must be known where it
/// stands, so what it waits on is forced: the comparisons that wait on it
/// asked at last and its defaults given, as where its statement ends.
/// Only these places make one, each by its maker, and forcing takes one
/// (`press`, `pressed`), so a step that has none of them cannot force: it
/// waits (`luminus_checker_state`, `Stop`). Who makes each is listed in
/// `luminus_tidy`, `forces_wait`.
#[derive(Clone, Copy)]
pub struct Boundary(Where);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Where {
    StatementEnds,
    DefinitionEnds,
    PathsMeet,
    ClaimRead,
    ForTheBlock,
}

impl Boundary {
    /// The end of a statement: a read bound in front, a statement of its
    /// own (`language/syntax.md`, Blocks), and a binding by a pattern,
    /// whose block reads what it takes apart where it stands.
    pub fn statement_ends() -> Self {
        Self(Where::StatementEnds)
    }

    /// The end of a definition, where nothing more will be solved
    /// (`language/syntax.md`, Unification): the measure of a definition
    /// that calls itself, decided once its cycle is walked.
    pub fn definition_ends() -> Self {
        Self(Where::DefinitionEnds)
    }

    /// Where paths meet, what each path leaves is read there
    /// (`language/syntax.md`, Where paths meet; `language/tokens.md`, A
    /// request that waits): an end of a `match`, the entry, a call and an
    /// exit of a loop, an exit of the body of `main`, and the measure of a
    /// loop, read over its calls.
    pub fn paths_meet() -> Self {
        Self(Where::PathsMeet)
    }

    /// A later request reads what an earlier one that waits takes
    /// (`language/tokens.md`, A request that waits): it presses that one,
    /// and waits for it only where that fixes nothing. The search for
    /// tokens alone reads a claim, so only this crate makes it.
    pub(crate) fn claim_read() -> Self {
        Self(Where::ClaimRead)
    }

    /// Whether what is still open once pressed is said where it was left
    /// out, LUS2002, as where the definition ends; elsewhere the step
    /// waits on it.
    fn says_what_is_open(self) -> bool {
        matches!(
            self.0,
            Where::DefinitionEnds | Where::PathsMeet | Where::ForTheBlock
        )
    }
}

/// What a statement decides for the rest of its block, read where the
/// statement ends (`language/syntax.md`, Application, Unification):
/// whether a local, or a value indexed in no place, has a cell, how a
/// binding by a pattern takes its value apart, where a write through a
/// path of a local reaches, and, where a loop begins, what it carries.
/// The rest of the block is read under what the statement decides, so
/// such a reading cannot wait for a later statement: what it waits on is
/// pressed, as the end of its statement presses it, and what is still
/// open is LUS2002 for it (`pressed`). The one door of such a reading:
/// `read` reads and writes nothing, since it is asked again once what it
/// waited on is pressed. A reading that may wait for a later statement,
/// which decides nothing for the rest of the block, waits instead
/// (`luminus_checker_state`, `Stop`). Time: as `pressed`.
pub fn decided_for_the_block<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    read: impl FnMut(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    pressed(check, Boundary(Where::ForTheBlock), read)
}

/// The rows of a `match`, and of a binding by a pattern, take the
/// scrutinee apart where it stands once the head of its type is known,
/// so they read the rest of that type there: what the walk of the
/// scrutinee woke is asked again, and the comparisons that still wait on
/// an unknown the type holds are asked at last, as the end of the
/// definition asks them. It ends there, as a statement does
/// (`Boundary::statement_ends`).
pub fn pattern_asks(check: &mut Tokens<'_, '_>, _: Boundary, type_: Value) -> Stopping<()> {
    at_an_end(check, |check| {
        drain(check)?;
        let unknowns = check.checker.rules.converting().unknowns_left(type_)?;
        comparisons_asked(check, &unknowns)
    })
}

/// These unknowns forced where `at` stands: the comparisons that wait on
/// them asked at last, then their stages given, defaults and all, as at
/// the end of their statement. Each comes after the unknowns its type
/// holds, which are pressed so too: a stage answers an unknown by its
/// type, as a hypothesis of `length(items) == n` answers a proof once
/// `items` is fixed. A request left to the defaults of its statement
/// that one of them is a binder of is answered before them, as the end
/// of its statement answers it before the defaults: a token as it
/// stands that alone answers it fixes the binder, and the default is
/// given only where none or several do (`language/tokens.md`, Where the
/// search runs). One no stage answers stays open.
pub fn press(check: &mut Tokens<'_, '_>, _: Boundary, unknowns: &[Unknown]) -> Stopping<()> {
    let unknowns = after_their_types(&mut check.checker.rules, unknowns)?;
    asked_for(check, &unknowns)?;
    let mut pressed = crate::waits::waiting::requests_left_to(check, &unknowns);
    pressed.extend(unknowns);
    defaults_for(check, &pressed)
}

/// The unknowns, each after the unknowns its type holds, at any depth,
/// once each. O(the unknowns met, each the unknowns its type holds).
// tidy(ends): each unknown once, by `seen`
fn after_their_types(
    rules: &mut luminus_rules::Check<'_>,
    unknowns: &[Unknown],
) -> Stopping<Vec<Unknown>> {
    let mut order = Vec::new();
    let mut seen: luminus_structures::Set<Unknown> = luminus_structures::Set::default();
    let mut work: Vec<(Unknown, bool)> = unknowns
        .iter()
        .rev()
        .map(|&unknown| (unknown, false))
        .collect();
    while let Some((unknown, its_type_read)) = work.pop() {
        if its_type_read {
            order.push(unknown);
            continue;
        }
        if !seen.insert(unknown) {
            continue;
        }
        work.push((unknown, true));
        let Some(type_) = rules.converting().entry_type(unknown) else {
            continue;
        };
        for held in rules.converting().unknowns_left(type_)?.into_iter().rev() {
            if !seen.contains(&held) {
                work.push((held, false));
            }
        }
    }
    Ok(order)
}

/// The comparisons that wait on these unknowns asked at last, as a
/// binding by a pattern asks those its value's type waits on.
fn asked_for(check: &mut Tokens<'_, '_>, unknowns: &[Unknown]) -> Stopping<()> {
    at_an_end(check, |check| {
        drain(check)?;
        comparisons_asked(check, unknowns)
    })
}

/// The comparisons that wait on these unknowns, asked at last in the
/// order they were kept, a difference left to the end of the definition.
fn comparisons_asked(check: &mut Tokens<'_, '_>, unknowns: &[Unknown]) -> Stopping<()> {
    let mut kept = Vec::new();
    for &unknown in unknowns {
        let unknowns = &luminus_checker_state::checker::unknowns(check.checker);
        let mut next = unknowns.first_waiting(unknown);
        while let Some(at) = next {
            if matches!(unknowns.step(at).what, Waits::Owed { .. })
                && !kept.contains(&(at as usize))
            {
                kept.push(at as usize);
            }
            next = unknowns.next_waiting(at);
        }
    }
    kept.sort_unstable();
    ask_at_last(check, kept, false)
}

/// The stages of these unknowns, where still open, as where their
/// statement ends, defaults and all. One no stage answers stays open.
fn defaults_for(check: &mut Tokens<'_, '_>, unknowns: &[Unknown]) -> Stopping<()> {
    at_an_end(check, |check| {
        for &unknown in unknowns {
            if check.checker.rules.writer().solution(unknown).is_none()
                && !check.checker.rules.entry_given_up(unknown)
            {
                stages(check, &Over::one(unknown.index()), Ending::Taken)?;
            }
        }
        drain(check)
    })
}

/// The one driver of a step that must have its answer where it stands, at
/// a place the text names (`Boundary`): it is asked, and where it waits
/// on an unknown that unknown is pressed (`press`), and the step is asked
/// again. Where pressing leaves the unknown open, the answer is LUS2002
/// for it, where it was left out, the error the end of the definition
/// gives (`language/syntax.md`, Unification), at an end of a definition
/// and where paths meet; at the end of a statement and where a later
/// request reads a claim, the step waits on it, passed up. A step that
/// has no boundary cannot be asked so: it waits on the unknown
/// (`luminus_checker_state`, `unknowns.rs`, `Waits`).
///
/// Lean elaborates so where it may not postpone
/// (`synthesizeSyntheticMVars` with `postpone := .no`: the pending
/// problems run again, the default instances are given, and what is still
/// stuck is reported), and GHC defaults what a binding group leaves.
///
/// Time: one press for each unknown the step waits on, each the
/// comparisons that wait on it and its stages, and one run of the step
/// more for each.
// tidy(waits stop_waits): the one driver that forces what a step waits on, at a boundary the text
// names (`Boundary`)
pub fn pressed<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    at: Boundary,
    mut step: impl FnMut(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    let mut asked: Vec<Unknown> = Vec::new();
    loop {
        let on = match step(check) {
            Err(Stop::Waits(on)) => on,
            answer => return answer,
        };
        let open = |check: &mut L| {
            let tokens = check.tokens();
            tokens.checker.rules.writer().solution(on).is_none()
                && !tokens.checker.rules.entry_given_up(on)
        };
        // A step waits only on an unknown not solved, and one pressed is
        // solved, or the press said so.
        if asked.contains(&on) || !open(check) {
            return Err(Wrong::malformed().into());
        }
        asked.push(on);
        press(&mut check.tokens(), at, &[on])?;
        if open(check) {
            return match at.says_what_is_open() {
                true => Err(luminus_checker_asking::unify::cannot_infer(
                    check.asking().checker,
                    on,
                )),
                false => Err(luminus_checker_state::checker::waits(on)),
            };
        }
    }
}

/// A stage of the list, in its order (`language/syntax.md`, What is left
/// out, Defaults):
///
/// 1. the search, for a token that waited where its call ended, which
///    only a token as it stands answers here (`luminus_checker_tokens`), or that waits
///    on what a request before it claimed, taken up where that is
///    written (`waiting.rs`); it comes before the stages that read
///    what a token fixes, as the content a read asks `Full` of;
/// 2. the value of its type, where the type has one;
/// 3. the table of instances, for a binder at a slot the table fills;
/// 4. a hypothesis in scope;
/// 5. the decisions of proofs (`luminus_checker_search`, `driver.rs`);
/// 6. its default, the equation of the binder with it, which waits as
///    any comparison where the default reads an unknown not written yet.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Token,
    OneValue,
    Table,
    Hypothesis,
    Deciders,
    Default,
}

const STAGES: [Stage; 6] = [
    Stage::Token,
    Stage::OneValue,
    Stage::Table,
    Stage::Hypothesis,
    Stage::Deciders,
    Stage::Default,
];

/// Where the stages are run from. What differs between them is which
/// stages take which unknown (`takes`) and when the deciders are asked
/// (`when`), and nothing else.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ending {
    /// Binders close before their statement ends: what a hypothesis
    /// among them answers is found while they are in scope.
    Scope,
    /// A proposition is answered where it stands, before the tokens of
    /// its statement: a decider that fails or waits leaves it for the end
    /// of the statement, which says why, as the part that made it marks.
    Stands,
    /// A statement ends.
    Statement,
    /// What an unknown waited on is solved, inside the statement that
    /// made it.
    Woken,
    /// What an unknown waited on where its statement had ended is solved:
    /// its stages are taken up as at that end, but one that answers
    /// nothing is left for a later statement, as at any wake.
    Taken,
    /// The definition ends: nothing more will be solved.
    Definition,
}

impl Ending {
    fn when(self) -> When {
        match self {
            Ending::Definition => When::Last,
            Ending::Stands => When::Quietly,
            Ending::Scope | Ending::Statement | Ending::Woken | Ending::Taken => When::Statement,
        }
    }

    /// Whether the statement that made the unknowns had ended: a stage
    /// that waits from here is taken up as at that end.
    fn ended(self) -> bool {
        matches!(self, Ending::Statement | Ending::Taken | Ending::Definition)
    }
}

/// Whether a stage takes an unknown of a role where the stages run from
/// `ending`. A default is given only where a statement ends: given
/// before, it fixes what the statement would fix; and at the end of the
/// definition the binder has it, with an equation that may still wait,
/// so no other stage takes the binder then.
fn takes(ending: Ending, stage: Stage, role: &Purpose) -> bool {
    let defaulted = matches!(
        role,
        Purpose::Binder {
            default: Some(_),
            ..
        } | Purpose::Token {
            default: Some(_),
            ..
        }
    );
    let left_out = matches!(role, Purpose::Binder { .. } | Purpose::Hole);
    match stage {
        Stage::Token => {
            matches!(ending, Ending::Statement | Ending::Taken)
                && matches!(role, Purpose::Token { .. })
        }
        // A token is answered by the search alone (`ValueOpen`).
        Stage::OneValue => !matches!(ending, Ending::Scope | Ending::Stands),
        Stage::Table | Stage::Hypothesis => {
            left_out && !(ending == Ending::Definition && defaulted)
        }
        Stage::Deciders => decides(role),
        Stage::Default => matches!(ending, Ending::Statement | Ending::Taken) && defaulted,
    }
}

/// What a stage did with an unknown. Where it waits on an unknown, that
/// is `Stop::Waits`, which the driver keeps (`stages`): the stages are
/// run again once it is solved.
enum Staged {
    Solved,
    /// It does not answer for it.
    NotMine,
}

impl From<bool> for Staged {
    fn from(solved: bool) -> Self {
        if solved {
            Staged::Solved
        } else {
            Staged::NotMine
        }
    }
}

/// An unknown still open, as its entry says where a stage is asked of it.
struct Open {
    unknown: Unknown,
    type_: Value,
    place: Place,
    role: Purpose,
}

/// An open unknown whose type is no token's: what a stage that builds a
/// value or picks one may be handed (the value of a type of one value,
/// the table, a default). A token is found, and built only by the search,
/// where no candidate answers and its constructor is visible
/// (`language/tokens.md`, Building): a stage that built one would make it
/// from nothing beside one in scope, or past a private constructor, and
/// the rules, which know no visibility, would admit it. So such a stage
/// takes this type, which only `ValueOpen::of` makes, and it reads the
/// class of the unknown's type, not the role it was made with: the role
/// is fixed where the unknown is made, before its type may be known.
mod value_open {
    use super::{Held, Open, Purpose, Stopping, Tokens};
    use luminus_checker_asking::view::HoldsAsking;
    use luminus_checker_state::checker::Reading as _;
    use luminus_rules::HoldsConverting;

    #[derive(Clone, Copy)]
    pub(super) struct ValueOpen<'a>(&'a Open);

    impl<'a> ValueOpen<'a> {
        /// The unknown, where its type is no token's: none where the
        /// class of its type is `tracked`, nor where a request of the
        /// search waits on that class or asks a fact, which the search
        /// answers.
        // tidy(waits stop_waits): a type whose class waits is no token's to the stages of a value,
        // which read it as it stands and each give way where it waits (`one_value`, `from_table`),
        // as it was read before
        // tidy(decides answered_by_search): a value stage is handed only what the search does not
        // answer
        pub(super) fn of(check: &mut Tokens<'_, '_>, open: &'a Open) -> Stopping<Option<Self>> {
            let searched = match open.role {
                Purpose::Token { mark, .. } => luminus_checker_asking::unify::answered_by_search(
                    &mut check.asking(),
                    mark,
                    open.type_,
                )?,
                // A type whose class waits is read as it stands by the
                // stages of a value, each of which gives way where it
                // waits (`one_value`, `from_table`).
                Purpose::Late
                | Purpose::Hole
                | Purpose::Binder { .. }
                | Purpose::Made
                | Purpose::Part
                | Purpose::Place { .. }
                | Purpose::Left
                | Purpose::Kind
                | Purpose::Failed(_)
                | Purpose::LoopValue { .. } => {
                    match check
                        .checker
                        .rules
                        .converting()
                        .held(None, open.type_, Held::Linear)
                        .refused_as_none()
                    {
                        Ok(held) => held == Some(Held::Tracked),
                        Err(luminus_checker_state::checker::Stop::Waits(_)) => false,
                        Err(stop) => return Err(stop),
                    }
                }
            };
            Ok((!searched).then_some(Self(open)))
        }
    }

    impl std::ops::Deref for ValueOpen<'_> {
        type Target = Open;

        fn deref(&self) -> &Open {
            self.0
        }
    }
}

impl Open {
    /// The unknown at `index`, where it is open (`is_open`).
    fn at(check: &mut Tokens<'_, '_>, index: usize) -> Stopping<Option<Self>> {
        if !Self::is_open(check.checker, index) {
            return Ok(None);
        }
        let entry = luminus_checker_state::checker::unknowns(check.checker)
            .at(index)
            .clone();
        Ok(Some(Self {
            unknown: entry.unknown,
            type_: check
                .checker
                .rules
                .converting()
                .entry_type(entry.unknown)
                .ok_or(Wrong::malformed())?,
            place: entry.place,
            role: entry.role.clone(),
        }))
    }

    /// Whether the unknown at `index` is open: not where it is solved,
    /// was given up, or is the kind of a function type, which no stage
    /// answers. Each of those stays so while the stages run, so an
    /// unknown found closed is never offered again (`Over::still_open`).
    fn is_open(check: &mut Checker<'_>, index: usize) -> bool {
        let entry = luminus_checker_state::checker::unknowns(check).at(index);
        // What stands for a part that failed is filled by no stage.
        let (unknown, unfilled) = (
            entry.unknown,
            matches!(entry.role, Purpose::Kind | Purpose::Failed(_)),
        );
        !(check.rules.entry_given_up(unknown)
            || unfilled
            || check.rules.writer().solution(unknown).is_some())
    }
}

/// What the stages are run over: the unknowns listed, in order, and then
/// those from a place on of the list of those no end of a statement has
/// looked at, or of all those made.
pub struct Over {
    listed: Vec<usize>,
    then: Then,
}

/// Where the unknowns after those an `Over` lists are read.
#[derive(Clone, Copy)]
enum Then {
    Unsettled(usize),
    Made(usize),
    Nothing,
}

impl Over {
    /// The unknowns no end of a statement has looked at, from that place
    /// of their list on.
    pub fn unsettled(from: usize) -> Self {
        Self {
            listed: Vec::new(),
            then: Then::Unsettled(from),
        }
    }

    /// The unknowns made from that index on.
    pub fn made(from: usize) -> Self {
        Self {
            listed: Vec::new(),
            then: Then::Made(from),
        }
    }

    /// One unknown.
    fn one(index: usize) -> Self {
        Self {
            listed: vec![index],
            then: Then::Nothing,
        }
    }

    /// What a later run of the stages offers after this one ran: those of
    /// it that are still open, in order, and then those made after it,
    /// read the same way. An unknown closed is closed for good
    /// (`Open::is_open`), so it is left out, and a run costs what is still
    /// open and what is new, not what the statement made. O(those it
    /// holds now).
    pub fn still_open(&self, check: &mut Checker<'_>) -> Self {
        let mut listed = Vec::new();
        for n in 0..self.count(check) {
            if let Some(index) = self.index(check, n)
                && Open::is_open(check, index)
            {
                listed.push(index);
            }
        }
        let unknowns = luminus_checker_state::checker::unknowns(check);
        let then = match self.then {
            Then::Unsettled(_) => Then::Unsettled(unknowns.unsettled().0),
            Then::Made(_) => Then::Made(unknowns.made()),
            Then::Nothing => Then::Nothing,
        };
        Self { listed, then }
    }

    /// How many there are now.
    fn count(&self, check: &mut Checker<'_>) -> usize {
        let unknowns = luminus_checker_state::checker::unknowns(check);
        self.listed.len()
            + match self.then {
                Then::Unsettled(from) => unknowns.unsettled().0.saturating_sub(from),
                Then::Made(from) => unknowns.made().saturating_sub(from),
                Then::Nothing => 0,
            }
    }

    /// The index of the `n`th, where it still stands.
    fn index(&self, check: &mut Checker<'_>, n: usize) -> Option<usize> {
        if let Some(&index) = self.listed.get(n) {
            return Some(index);
        }
        let n = n - self.listed.len();
        let unknowns = luminus_checker_state::checker::unknowns(check);
        match self.then {
            Then::Unsettled(from) => unknowns.unsettled_at(from + n),
            Then::Made(from) => (from + n < unknowns.made()).then_some(from + n),
            Then::Nothing => None,
        }
    }
}

/// What a statement says of an unknown it made that no stage answered:
/// a token the search did not find, or a value of the program left out.
fn unanswered(check: &mut Tokens<'_, '_>, index: usize) -> Stopping<()> {
    let Some(open) = Open::at(check, index)? else {
        return Ok(());
    };
    // A value of the program left out, or a `_` where one is asked, the
    // rules refuse where it stands (`Typing::found_value`); what else is
    // open is said where the definition ends.
    if let Purpose::Token { name, .. } = open.role {
        // A request that waited for the end of its statement and that no
        // token, as it stands, answers there (`language/tokens.md`, Where
        // the search runs).
        return Err(check.checker.error_found_by(
            Code::CannotInfer,
            "tokens.md#the-search-for-tokens",
            open.place,
            Message::new(
                "no token in scope, as it stands where the statement ends, answers `{name}`: give it by name",
            )
            .with("name", Named::Text(name.unwrap_or_default())),
        ));
    }
    Ok(())
}

/// The stage of the one value of a type. The type is read under the
/// refinement the unknown was made under: a branch that learned `a` is
/// `.Zero` has ended by now, and `a <= b` has one value there alone.
// tidy(drops_error): the error of the one value is read by `decided` once the scope of the unknown
// is left: the solution is asked only of a value
// tidy(waits stop_waits): a type that waits has no one value as it stands: the stage gives way to
// those after it, as one of a type of several values does
fn one_value(check: &mut Tokens<'_, '_>, open: ValueOpen<'_>) -> Stopping<bool> {
    let (only, solved) = luminus_rules::Typing::in_scope_of(check, open.unknown, |check| {
        let only = check.checker.rules.converting().one_value(open.type_);
        let solved = match only {
            Ok(Some(only)) => check
                .checker
                .rules
                .writing()
                .solve_to(open.unknown, only, None)
                .map(|solved| solved.refused_as_none().map(|solved| solved.is_some())),
            // The error of `only` is read below (`decided`).
            Ok(None) | Err(_) => Ok(Ok(false)),
        };
        (only, solved)
    })
    .map_err(|wrong| blame(check.checker, wrong.into(), open.place))?;
    // A type that waits has no one value as it stands: the stage gives
    // way to those after it, as one of a type of several values does, and
    // the unknown is offered it again where its statement ends.
    match only.decided() {
        Ok(Ok(Some(_))) => solved?,
        Ok(Ok(None)) | Err(Stop::Waits(_)) => Ok(false),
        Ok(Err(refused)) => Err(blame(check.checker, refused.wrong().into(), open.place)),
        Err(stop) => Err(stop),
    }
}

/// The stage of the table of instances (`luminus_checker_asking`, `instances.rs`, `from_table`),
/// in the scope and under the refinement the unknown was made in, before
/// any hypothesis or decider.
// tidy(decides in_own_scope): the stage of the table of instances
fn from_table(check: &mut Tokens<'_, '_>, by: &ByStages, open: ValueOpen<'_>) -> Stopping<bool> {
    let filled = in_own_scope(check, open.unknown, |check, _| {
        luminus_checker_asking::instances::from_table(
            &mut check.asking(),
            by,
            open.unknown,
            open.type_,
        )
    });
    filled
        .map_err(Stop::from)
        .and_then(|filled| filled)
        .map_err(|stop| blame(check.checker, stop, open.place))
}

/// The stage of a default: the equation of the binder with it, a
/// comparison as any. Where its value reads an unknown the binder's scope
/// cannot write yet, it waits on that unknown and is taken up once it is
/// solved (`language/syntax.md`, Defaults).
// tidy(decides in_own_scope): the stage of a default, which reads the binder where it was made
fn default(check: &mut Tokens<'_, '_>, open: ValueOpen<'_>) -> Stopping<()> {
    let (Purpose::Binder {
        default: Some(default),
        ..
    }
    | Purpose::Token {
        default: Some(default),
        ..
    }) = open.role
    else {
        return Err(Wrong::malformed().into());
    };
    let (unknown, at) = (open.unknown, open.place);
    let place = luminus_checker_state::checker::unknowns(check.checker)
        .entry(unknown)
        .place;
    // Read and compared in the unknown's scope, under its refinement.
    in_own_scope(check, unknown, |check, _| {
        let binder = check.checker.rules.writing().unknown_read_here(unknown)?;
        compare(&mut check.asking(), default, binder, place)
    })
    .map_err(Stop::from)
    .and_then(|compared| compared)
    .map_err(|stop| blame(check.checker, stop, at))
}

/// Whether the decisions of proofs answer for an unknown of a role: a
/// `_`, and a binder left out with no default, which its default answers
/// for otherwise.
fn decides(role: &Purpose) -> bool {
    // A fact a call left to the search that no fact in scope answers,
    // once what its type waited on is fixed, is decided as a binder
    // left out is.
    matches!(
        role,
        Purpose::Hole | Purpose::Binder { default: None, .. } | Purpose::Token { .. }
    )
}
