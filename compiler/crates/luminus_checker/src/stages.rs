//! The stages that fill what a statement left open, one driver for
//! all of them (`stages`, `staged`): the search for tokens (`token`),
//! the value of a type of one value, the table of instances, a
//! hypothesis in scope (`Hypotheses`), the decisions of proofs and the
//! default, each in its order (`Stage`), and the drain of what woke
//! (`drain`, `part_ends`), each step woken taken up where it stopped.
//!
//! A stage decides an unknown only in the scope it was made in
//! (`in_own_scope`, `Own`). A value stage reads what it may fill from the
//! class of the unknown's type (`ValueOpen`), never from the role it was
//! made with.
//!
//! Time: the stages of each unknown, each once, beside what each
//! solution wakes.

use crate::blame::blame;
use crate::deciders::{Decision, When};
use crate::elaboration::{Elab, Elaborator, Stop};
use crate::names::At;
use crate::unify::{
    AtLast, Since, at_an_end, candidates, compare, hole_runs, owed_at_last, owed_compared,
};
use crate::unknowns::{Purpose, Waiting, Waits};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::{Class, Read as _, Unknown};
use luminus_rules::{Held, Refusal, Value, Wrong};
use value_open::ValueOpen;

/// Asks that a type found fit the type expected at a place: refused where
/// they differ, kept where the rules owe it (`luminus_rules`, `owed.rs`).
/// Then asks again every comparison that an unknown solved since has
/// woken.
pub(crate) fn fits(check: &mut Elaborator<'_>, found: Value, expected: Value, at: At) -> Elab<()> {
    let place = check.elaboration.place(at);
    compare(check, found, expected, place)?;
    drain(check)
}

/// Takes up what was woken, until nothing is: a comparison is asked
/// again, and a walk goes on (`walk.rs`).
pub(crate) fn drain(check: &mut Elaborator<'_>) -> Elab<()> {
    drain_since(check, 0)
}

/// Takes up what was woken since `mark` (`Unknowns::woken_so_far`), and
/// what that wakes: what was woken before is left to whoever is taking
/// it up, a loop further out, so a step taken up comes after the one that
/// woke it and never after one that only stood beside it. A walk taken
/// up drains all that is woken once it is done (the mark goes back to
/// the first woken), so from the first one on, the loop reads from the
/// first woken: one loop, and no level of the stack for each walk taken
/// up. Where the run holds what is woken to the end of the statement,
/// nothing is taken up here: a step that cannot wait takes up what it
/// woke through `part_ends`, held or not, so this is private.
/// O(the steps taken up) beside what each costs.
pub(crate) fn drain_since(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    let woken = check.limits().tuning.woken;
    if crate::elaboration::unknowns(check).holds_woken(woken) {
        return Ok(());
    }
    let mut mark = mark;
    while let Some(kept) = crate::unknowns::next_ready(check, mark, woken) {
        let waiting = crate::elaboration::step(check, kept);
        match waiting.what {
            Waits::Done => {}
            Waits::Owed(owed) => {
                let place = waiting.place;
                luminus_rules::Typing::where_asked(check, &owed.comparison(), |check| {
                    owed_compared(check, owed, place, kept)
                })??;
            }
            Waits::Kind(ref question) => {
                let (question, place) = (question.clone(), waiting.place);
                crate::elaboration::unknowns(check).settle(kept);
                let asked = check.kind_asked(question);
                asked.map_err(|refusal| blame(check, Stop::Refusal(refusal), place.at))?;
            }
            // A walk taken up may solve what wakes the next, which is
            // taken up after it, before anything woken earlier.
            Waits::Walk(_) => {
                check.nested(|check| crate::walk::take_up_woken(check, kept))?;
                mark = 0;
            }
            Waits::Stages { unknown, ended } => {
                crate::elaboration::unknowns(check).settle(kept);
                let ending = match ended {
                    true => Ending::Taken,
                    false => Ending::Woken,
                };
                check.nested(|check| stages(check, Over::One(unknown.index()), ending))?;
            }
        }
    }
    Ok(())
}

/// A part ends where it meets its type (`expression.rs`, `checked`):
/// what its meeting woke since `mark` is taken up, held or not, as at
/// the end of a statement.
pub(crate) fn part_ends(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    at_an_end(check, |check| drain_since(check, mark))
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
pub(crate) fn stages(check: &mut Elaborator<'_>, over: Over, ending: Ending) -> Elab<()> {
    let mut begin = 0;
    loop {
        let end = over.count(check);
        if begin >= end {
            return Ok(());
        }
        if matches!(ending, Ending::Statement | Ending::Definition) {
            for n in begin..end {
                if let Some(index) = over.index(check, n) {
                    held_hole(check, index)?;
                }
            }
        }
        let mut answered = vec![false; end - begin];
        for stage in STAGES {
            for n in begin..end {
                if answered[n - begin] {
                    continue;
                }
                let Some(index) = over.index(check, n) else {
                    continue;
                };
                let Some(open) = Open::at(check, index)? else {
                    continue;
                };
                if !takes(ending, stage, &open.role) {
                    continue;
                }
                match staged(check, stage, &open, ending)? {
                    Staged::Solved => {
                        answered[n - begin] = true;
                        drain(check)?;
                    }
                    Staged::Waits(on) => {
                        answered[n - begin] = true;
                        // One that waits on itself is asked again when
                        // the definition ends.
                        if on != open.unknown {
                            let place = check.elaboration.place(open.at);
                            crate::elaboration::unknowns(check).wait_new(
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
                    Staged::NotMine => {}
                }
            }
        }
        if ending == Ending::Statement {
            for n in begin..end {
                if !answered[n - begin]
                    && let Some(index) = over.index(check, n)
                {
                    unanswered(check, index)?;
                }
            }
        }
        begin = end;
    }
}

/// A stage asked of an unknown that is open.
pub(crate) fn staged(
    check: &mut Elaborator<'_>,
    stage: Stage,
    open: &Open,
    ending: Ending,
) -> Elab<Staged> {
    let by = ByStages(());
    Ok(match stage {
        // A token of a type not known yet waits for it, and so does one
        // no token answers whose type holds an unknown: the environment
        // the statement's lambda closes may fix it (`environment.rs`).
        Stage::Token if matches!(open.role, Purpose::Token { mark, .. } if !answered_by_search(check, mark, open.type_)?) => {
            Staged::NotMine
        }
        Stage::Token if matches!(open.role, Purpose::Token { .. }) => {
            match check.waits_on(open.type_)? {
                Some(on) => Staged::Waits(on),
                None => match token(check, open, ending)? {
                    Staged::NotMine => match check.unknown_held(open.type_)? {
                        Some(on) if on != open.unknown => Staged::Waits(on),
                        _ => Staged::NotMine,
                    },
                    staged => staged,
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
        Stage::Hypothesis => in_own_scope(check, open.unknown, |check, own| {
            hypothesis(check, &by, own, open.type_, open.at)
        })
        .map_err(Stop::from)
        .and_then(|found| found)
        .map_err(|stop| blame(check, stop, open.at))?
        .into(),
        Stage::Deciders => {
            let when = ending.when();
            match in_own_scope(check, open.unknown, |check, own| {
                crate::deciders::decide(check, &by, own, open.type_, open.at, when)
            })?? {
                Decision::Solved => Staged::Solved,
                Decision::Waits(on) => Staged::Waits(on),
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
/// found where it stands, with no move (`tokens/`); or the unknown it
/// waits on, where a request that waits holds what answers it or the
/// deciders cannot compare its part yet (`tokens/waiting.rs`). Taken up
/// where what it waited on is solved, or where the definition ends, it
/// answers or waits on, and says nothing where nothing answers: a part
/// that waited on its type, as a lambda's environment, is answered by
/// that part (`environment.rs`), and what is left is said where the
/// definition ends.
pub(crate) fn token(check: &mut Elaborator<'_>, open: &Open, ending: Ending) -> Elab<Staged> {
    let Purpose::Token { later, .. } = &open.role else {
        return Ok(Staged::NotMine);
    };
    let (unknown, type_, at) = (open.unknown, open.type_, open.at);
    // The token is found, and used where its binder stood, in the scope
    // the unknown was made in, under the refinement it was made under.
    let found = in_own_scope(check, unknown, |check, _| {
        let crate::names::At::Node(node) = at else {
            return Ok::<_, crate::elaboration::Stop>(Staged::NotMine);
        };
        // The search reads the path to where the request stood.
        let stood = crate::tokens::index::stand_at(check, Some(later));
        // Taken up once what it waited on is solved, the search says
        // nothing where nothing answers: a part that waited on its type,
        // as a lambda's environment, answers it (`environment.rs`), and
        // what is left is said where the definition ends.
        let settled = match ending {
            Ending::Statement => crate::tokens::settled(check, node, type_),
            _ => crate::elaboration::attempt(check, |check| {
                Ok(match crate::tokens::settled(check, node, type_) {
                    Ok(Some(settled)) => crate::elaboration::Tried::Kept(settled),
                    Ok(None) | Err(_) => crate::elaboration::Tried::GivenUp(()),
                })
            })
            .map(|tried| match tried {
                crate::elaboration::Tried::Kept(settled) => Some(settled),
                crate::elaboration::Tried::GivenUp(()) => None,
            }),
        };
        crate::tokens::index::stand_back(check, stood);
        let Some(settled) = settled? else {
            // A tuple of tokens, as the type of an environment, is built
            // where the request stood, each field found as a binder left
            // out is, as the search of a call builds it, where its
            // statement ends.
            if ending != Ending::Statement || !crate::tokens::buildable(check, type_)? {
                return Ok(Staged::NotMine);
            }
            let expected = check.as_type(type_)?;
            let (built, _) = luminus_rules::Typing::resumed(check, later, (), |check, ()| {
                crate::statements::block_value(check, node, None, Some(expected))
            })?;
            let fitted = check.fill_unknown(unknown, built?)?;
            crate::unify::fitted_at(check, fitted, at)?;
            return Ok(Staged::Solved);
        };
        let (value, path) = match settled {
            crate::tokens::Settled::Token(local, path) => {
                let mut value = Value::Local(local);
                for &field in &path {
                    value = check.field_of(value, field)?;
                }
                (value, Some((local, path)))
            }
            crate::tokens::Settled::Fact(value) => (value, None),
            crate::tokens::Settled::Waits(on) => return Ok(Staged::Waits(on)),
            crate::tokens::Settled::Refuted => {
                return crate::deciders::contradicted(check, unknown, type_, at).map(Staged::from);
            }
        };
        let held = match check.type_of_waiting(value)? {
            Some(held) => held,
            None => match path {
                Some((local, _)) => check.local_type(local),
                None => return Err(luminus_rules::Wrong::Malformed.into()),
            },
        };
        let tried = crate::elaboration::attempt(check, |check| {
            Ok(
                match crate::unify::fit(check, held, type_).is_ok()
                    && check.solve_to(unknown, value, None)?.is_ok()
                {
                    true => crate::elaboration::Tried::Kept(()),
                    false => crate::elaboration::Tried::GivenUp(()),
                },
            )
        })?;
        if let crate::elaboration::Tried::GivenUp(()) = tried {
            return Ok(Staged::NotMine);
        }
        // A token is used where its binder stood; a fact is copied.
        let Some((local, path)) = path else {
            return Ok(Staged::Solved);
        };
        let (used, _) = luminus_rules::Typing::resumed(check, later, (), |check, ()| {
            let subjects: Vec<luminus_rules::Subject> =
                path.iter().map(|_| check.subject()).collect();
            let mut part = check.variable(luminus_rules::Fresh::NEW, local)?;
            for (field, subject) in path.into_iter().zip(subjects.into_iter().rev()) {
                part = check.projection(luminus_rules::Fresh::NEW, part, &subject, field)?;
            }
            Ok::<_, crate::elaboration::Stop>(part)
        })?;
        let _used = used?;
        Ok(Staged::Solved)
    });
    found
        .map_err(Stop::from)
        .and_then(|found| found)
        .map_err(|stop| blame(check, stop, at))
}

/// Fills an unknown with a hypothesis in scope, where its type is one
/// that is looked for there: a fact by the search (`tokens/facts.rs`);
/// a proposition that holds no unknown by the innermost variable, or
/// field of a record or of a tuple in scope, whose type converts with
/// it, any proof saying the same (`language/syntax.md`, A proposition
/// left out). The cost is that of `Hypotheses`.
pub(crate) fn hypothesis(
    check: &mut Elaborator<'_>,
    _: &ByStages,
    own: &Own,
    type_: Value,
    at: At,
) -> Elab<bool> {
    let unknown = own.unknown();
    if crate::tokens::is_fact(check, type_)? {
        return crate::tokens::fact(check, own, type_, at);
    }
    if !matches!(check.found_in_scope(type_), Ok(true)) {
        return Ok(false);
    }
    for (value, held) in candidates(check, own, type_)? {
        if check.converts_as_it_stands(held, type_)?
            && check.solve_to(unknown, value, None)?.is_ok()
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
/// A proposition left out). Where no choice answers them all, none is
/// kept, and what stays open is said where the definition ends. Every
/// choice is a variable in scope, erased, so none changes what runs.
/// Time: the product of the hypotheses that unify with each, at worst,
/// each tried by one comparison; one where the first choices answer.
pub(crate) fn propositions_with_unknowns(check: &mut Elaborator<'_>, since: usize) -> Elab<()> {
    let mut open = Vec::new();
    let mut next = since;
    while let Some(index) = crate::elaboration::unknowns(check).unsettled_at(next) {
        next += 1;
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        if check.entry_given_up(entry.unknown)
            || !matches!(
                entry.role,
                Purpose::Binder { default: None, .. } | Purpose::Hole { .. }
            )
            || check.writer().solution(entry.unknown).is_some()
        {
            continue;
        }
        let unknown = entry.unknown;
        let type_ = check.entry_type(unknown).ok_or(Wrong::Malformed)?;
        // A fact is the search's: it unified its open arguments with
        // each fact in scope when the statement ended.
        if in_own_scope(check, unknown, |check, _| {
            matches!(check.found_in_scope(type_), Ok(true))
                && !matches!(crate::tokens::is_fact(check, type_), Ok(true))
        })? {
            open.push((unknown, type_));
        }
    }
    if !open.is_empty() {
        answer_all(check, &open)?;
    }
    Ok(())
}

/// Answers each of `open` in order by the hypotheses that unify with it,
/// innermost first: whether every one is answered. A choice that leaves a
/// later one with no answer is given up with what it solved, and the next
/// is tried. The choices made are a stack of their own, one for each
/// proposition, so the depth is no nesting.
pub(crate) fn answer_all<'s>(check: &mut Elaborator<'s>, open: &[(Unknown, Value)]) -> Elab<bool> {
    // For each proposition answered so far: what may answer it, the next
    // of those to try, and the attempt the one taken was made in.
    struct Choice<'s> {
        found: Vec<(Value, Value)>,
        next: usize,
        trial: Option<crate::elaboration::Attempt<'s>>,
    }
    let mut choices: Vec<Choice<'s>> = Vec::with_capacity(open.len());
    loop {
        let at = choices.len();
        if at == open.len() {
            for choice in choices.into_iter().rev() {
                if let Some(trial) = choice.trial {
                    crate::elaboration::keep(check, trial);
                }
            }
            return Ok(true);
        }
        let (unknown, type_) = open[at];
        if check.writer().solution(unknown).is_some() {
            choices.push(Choice {
                found: Vec::new(),
                next: 0,
                trial: None,
            });
            continue;
        }
        let found = in_own_scope(check, unknown, |check, own| candidates(check, own, type_))??;
        choices.push(Choice {
            found,
            next: 0,
            trial: None,
        });
        // Take the next choice that fits at the top, giving up the choices
        // below it that have none left.
        loop {
            let Some(top) = choices.last_mut() else {
                return Ok(false);
            };
            if let Some(trial) = top.trial.take() {
                crate::elaboration::give_up(check, trial);
            }
            let (unknown, type_) = open[choices.len() - 1];
            let top = choices.last_mut().ok_or(Wrong::Malformed)?;
            let Some(&(value, held)) = top.found.get(top.next) else {
                choices.pop();
                continue;
            };
            top.next += 1;
            let trial = crate::elaboration::begin_attempt(check);
            let fits = in_own_scope(check, unknown, |check, _| {
                Ok::<_, crate::elaboration::Stop>(
                    crate::unify::fit(check, held, type_).is_ok()
                        && check.solve_to(unknown, value, None)?.is_ok(),
                )
            })??;
            if fits && drain(check).is_ok() {
                choices.last_mut().ok_or(Wrong::Malformed)?.trial = Some(trial);
                break;
            }
            crate::elaboration::give_up(check, trial);
        }
    }
}

/// Runs the stages that read the scope over the unknowns made since
/// `since` (`Ending::Scope`): where a type is written under binders that
/// close before its statement ends, its hypotheses are found while they
/// are in scope. The unknowns stay for the end of their statement.
pub(crate) fn settle_hypotheses(check: &mut Elaborator<'_>, since: Since) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, Over::Unsettled(since.unknowns), Ending::Scope)
    })
}

/// Runs the stages that read the scope over one unknown, where the walk
/// stands (`Ending::Stands`): a proposition a call leaves out whose type
/// holds no unknown, answered by a hypothesis in scope or a decider
/// before the tokens of its statement are searched (`language/syntax.md`,
/// A proposition left out). One that no stage answers stays for the end
/// of its statement, which says why.
pub(crate) fn answered_where_it_stands(check: &mut Elaborator<'_>, unknown: Unknown) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        stages(check, Over::One(unknown.index()), Ending::Stands)
    })
}

/// Asks at last the comparisons kept at these places that still wait:
/// two calls of one definition whose opened forms wait on an unknown are
/// compared by their arguments, which may solve it. The end of a
/// definition asks every one, and a difference is refused there
/// (`blames`); a binding by a pattern asks those its value's type waits
/// on (`pattern_asks`) and leaves a difference to the end.
pub(crate) fn ask_at_last(check: &mut Elaborator<'_>, kept: Vec<usize>, blames: bool) -> Elab<()> {
    for kept in kept {
        let waiting = crate::elaboration::step(check, kept as u32);
        let Waits::Owed(owed) = waiting.what else {
            continue;
        };
        let place = waiting.place;
        let comparison = owed.comparison();
        let (found, expected) = (comparison.found(), comparison.expected());
        // Kept where the rules discharge it; what any other answer did is
        // taken back.
        // An answer given up leaves what it waits on, or that the two are
        // apart, and none of its values.
        let tried = luminus_rules::Typing::where_asked(check, &comparison, |check| {
            crate::elaboration::attempt(check, |check| {
                Ok(match owed_at_last(check, owed) {
                    Ok(AtLast::Discharged) => crate::elaboration::Tried::Kept(()),
                    Ok(other) => crate::elaboration::Tried::GivenUp(Ok(other)),
                    Err(wrong) => crate::elaboration::Tried::GivenUp(Err(wrong)),
                })
            })
        })?;
        let compared = match tried? {
            crate::elaboration::Tried::Kept(()) => Ok(AtLast::Discharged),
            crate::elaboration::Tried::GivenUp(other) => other,
        };
        match compared {
            Ok(AtLast::Discharged) => {
                crate::elaboration::unknowns(check).settle(kept as u32);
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
                if blames
                    && check
                        .elaboration
                        .logs
                        .late
                        .iter()
                        .any(|late| Some(late.unknown()) == on)
                {
                    let unknowns = crate::elaboration::unknowns(check);
                    unknowns.settle(kept as u32);
                    let run = &mut check.elaboration;
                    run.logs
                        .late_comparisons
                        .push(crate::elaboration::LateComparison { owed, place });
                }
            }
            Ok(AtLast::Apart) if !blames => {}
            Ok(AtLast::Apart) => {
                let error = luminus_rules::Typing::where_asked(check, &comparison, |check| {
                    crate::printer::mismatch(
                        check,
                        found,
                        expected,
                        "theory.md#conversion-and-equality",
                        place.at,
                    )
                })?;
                return Err(error);
            }
            Err(wrong) => {
                return Err(blame(check, wrong.into(), place.at));
            }
        }
    }
    Ok(())
}

/// A binding by a pattern takes its value apart where it stands, so its
/// rows read the type of the value there: what the walk of the value woke
/// is asked again, and the comparisons that still wait on an unknown the
/// type holds are asked at last, as the end of the definition asks them.
pub(crate) fn pattern_asks(check: &mut Elaborator<'_>, type_: Value) -> Elab<()> {
    at_an_end(check, |check| patterns_asked(check, type_))
}

/// `pattern_asks`, where held wakes are taken up: the value of a binding
/// by a pattern ends there, as a statement does, since the rest of its
/// block reads what it takes apart.
pub(crate) fn patterns_asked(check: &mut Elaborator<'_>, type_: Value) -> Elab<()> {
    drain(check)?;
    let unknowns = check.unknowns_held(type_)?;
    comparisons_asked(check, &unknowns)
}

/// A step that reads where it stands and needs these unknowns solved, as
/// where paths meet a request that waits on them (`tokens/waiting.rs`,
/// `pressed`): the comparisons that still wait on them are asked at last,
/// as a binding by a pattern asks those its value's type waits on.
pub(crate) fn asked_for(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    at_an_end(check, |check| {
        drain(check)?;
        comparisons_asked(check, unknowns)
    })
}

/// The comparisons that wait on these unknowns, asked at last in the
/// order they were kept, a difference left to the end of the definition.
pub(crate) fn comparisons_asked(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    let mut kept = Vec::new();
    for &unknown in unknowns {
        let unknowns = &crate::elaboration::unknowns(check);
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
/// statement ends, defaults and all: a step that reads where it stands
/// presses them, as at the end of their statement (`tokens/waiting.rs`,
/// `pressed`). One no stage answers stays open.
pub(crate) fn defaults_for(check: &mut Elaborator<'_>, unknowns: &[Unknown]) -> Elab<()> {
    at_an_end(check, |check| {
        for &unknown in unknowns {
            if check.writer().solution(unknown).is_none() && !check.entry_given_up(unknown) {
                stages(check, Over::One(unknown.index()), Ending::Taken)?;
            }
        }
        drain(check)
    })
}

/// A stage of the list, in its order (`language/syntax.md`, What is left
/// out, Defaults):
///
/// 1. the search, for a token that waited where its call ended, which
///    only a token as it stands answers here (`tokens/`), or that waits
///    on what a request before it claimed, taken up where that is
///    written (`tokens/waiting.rs`); it comes before the stages that read
///    what a token fixes, as the content a read asks `Full` of;
/// 2. the value of its type, where the type has one;
/// 3. the table of instances, for a binder at a slot the table fills;
/// 4. a hypothesis in scope;
/// 5. the decisions of proofs (`deciders.rs`);
/// 6. its default, the equation of the binder with it, which waits as
///    any comparison where the default reads an unknown not written yet.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stage {
    Token,
    OneValue,
    Table,
    Hypothesis,
    Deciders,
    Default,
}

pub(crate) const STAGES: [Stage; 6] = [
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
pub(crate) enum Ending {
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
    pub(crate) fn when(self) -> When {
        match self {
            Ending::Definition => When::Last,
            Ending::Stands => When::Quietly,
            Ending::Scope | Ending::Statement | Ending::Woken | Ending::Taken => When::Statement,
        }
    }

    /// Whether the statement that made the unknowns had ended: a stage
    /// that waits from here is taken up as at that end.
    pub(crate) fn ended(self) -> bool {
        matches!(self, Ending::Statement | Ending::Taken | Ending::Definition)
    }
}

/// Whether a stage takes an unknown of a role where the stages run from
/// `ending`. A default is given only where a statement ends: given
/// before, it fixes what the statement would fix; and at the end of the
/// definition the binder has it, with an equation that may still wait,
/// so no other stage takes the binder then.
pub(crate) fn takes(ending: Ending, stage: Stage, role: &Purpose) -> bool {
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
    let left_out = matches!(role, Purpose::Binder { .. } | Purpose::Hole { .. });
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

/// What a stage did with an unknown.
pub(crate) enum Staged {
    Solved,
    /// It waits on that unknown: the stages are run again once it is
    /// solved.
    Waits(Unknown),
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
pub(crate) struct Open {
    pub(crate) unknown: Unknown,
    pub(crate) type_: Value,
    pub(crate) at: At,
    pub(crate) role: Purpose,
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
pub(crate) mod value_open {
    use super::{Elab, Elaborator, Held, Open, Purpose};

    #[derive(Clone, Copy)]
    pub(crate) struct ValueOpen<'a>(&'a Open);

    impl<'a> ValueOpen<'a> {
        /// The unknown, where its type is no token's: none where the
        /// class of its type is `tracked`, nor where a request of the
        /// search waits on that class or asks a fact, which the search
        /// answers.
        pub(super) fn of(check: &mut Elaborator<'_>, open: &'a Open) -> Elab<Option<Self>> {
            let searched = match open.role {
                Purpose::Token { mark, .. } => super::answered_by_search(check, mark, open.type_)?,
                _ => matches!(
                    check.held(None, open.type_, Held::Linear),
                    Ok(Held::Tracked)
                ),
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

/// Whether a request left to the search is the search's to answer, read
/// from its type: a token's, a fact, or one whose class is not known yet.
/// One whose type turned out to hold no token, as `instance: A.Instance`
/// once `A` is fixed, is a binder left out as any other: a comparison
/// solves it and a value stage fills it. O(the class of the type).
pub(crate) fn answered_by_search(
    check: &mut Elaborator<'_>,
    mark: Option<Class>,
    type_: Value,
) -> Elab<bool> {
    Ok(match check.held(mark, type_, Held::Linear) {
        Ok(Held::Tracked) | Err(Refusal::Stuck(_)) => true,
        _ => crate::tokens::is_fact(check, type_)?,
    })
}

impl Open {
    /// The unknown at `index`, where it is open: none where it is solved,
    /// was given up, or is the kind of a function type, which no stage
    /// answers.
    pub(crate) fn at(check: &mut Elaborator<'_>, index: usize) -> Elab<Option<Self>> {
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        if check.entry_given_up(entry.unknown)
            || matches!(entry.role, Purpose::Kind)
            || check.writer().solution(entry.unknown).is_some()
        {
            return Ok(None);
        }
        Ok(Some(Self {
            unknown: entry.unknown,
            type_: check.entry_type(entry.unknown).ok_or(Wrong::Malformed)?,
            at: entry.place.at,
            role: entry.role.clone(),
        }))
    }
}

/// What the stages are run over: the unknowns no end of a statement has
/// looked at, from a place of that list on; those made from an index on;
/// or one.
#[derive(Clone, Copy)]
pub(crate) enum Over {
    Unsettled(usize),
    Made(usize),
    One(usize),
}

impl Over {
    /// How many there are now.
    pub(crate) fn count(self, check: &mut Elaborator<'_>) -> usize {
        let unknowns = crate::elaboration::unknowns(check);
        match self {
            Over::Unsettled(from) => unknowns.unsettled().0.saturating_sub(from),
            Over::Made(from) => unknowns.len().saturating_sub(from),
            Over::One(_) => 1,
        }
    }

    /// The index of the `n`th, where it still stands.
    pub(crate) fn index(self, check: &mut Elaborator<'_>, n: usize) -> Option<usize> {
        let unknowns = crate::elaboration::unknowns(check);
        match self {
            Over::Unsettled(from) => unknowns.unsettled_at(from + n),
            Over::Made(from) => (from + n < unknowns.len()).then_some(from + n),
            Over::One(index) => (n == 0).then_some(index),
        }
    }
}

/// That a stage is asked by the driver of stages: the table of
/// instances, a hypothesis and the deciders each take one, and `staged`
/// is its one maker, so no other place runs a stage of its own.
pub(crate) struct ByStages(());

/// LUS2021 for a `_` given to a binder whose mark says it runs, whatever
/// a stage would give it.
pub(crate) fn held_hole(check: &mut Elaborator<'_>, index: usize) -> Elab<()> {
    let entry = crate::elaboration::unknowns(check).at(index).clone();
    if let (
        false,
        Purpose::Hole {
            owed: Some((mark, type_)),
        },
    ) = (check.entry_given_up(entry.unknown), &entry.role)
    {
        let (unknown, at, mark, type_) = (entry.unknown, entry.place.at, *mark, *type_);
        if let Ok(Held::Free | Held::Linear) = check.held(mark, type_, Held::Linear) {
            return Err(hole_runs(check, unknown, at));
        }
    }
    Ok(())
}

/// What a statement says of an unknown it made that no stage answered:
/// a token the search did not find, or a value of the program left out.
pub(crate) fn unanswered(check: &mut Elaborator<'_>, index: usize) -> Elab<()> {
    let Some(open) = Open::at(check, index)? else {
        return Ok(());
    };
    let at = open.at;
    let (owed, code) = match open.role {
        Purpose::Token { name, .. } => {
            return Err(check.elaboration.error(
                Code::NotBuiltYet,
                at,
                Message::new("the compiler does not search for the token `{name}` yet ({section})")
                    .with("name", Named::Text(name.unwrap_or_default()))
                    .with(
                        "section",
                        Named::Text("tokens.md#the-search-for-tokens".to_owned()),
                    ),
            ));
        }
        Purpose::Binder {
            default: None,
            owed,
            ..
        } => (owed, Code::WrongNumberOfArguments),
        Purpose::Hole { owed } => (owed, Code::HoleInRuntimePosition),
        _ => return Ok(()),
    };
    if let Some((mark, type_)) = owed
        && let Ok(Held::Free | Held::Linear) = check.held(mark, type_, Held::Linear)
    {
        return Err(check.elaboration.error(
            code,
            at,
            Message::new("a value of the program is asked here: write it"),
        ));
    }
    Ok(())
}

/// The stage of the one value of a type. The type is read under the
/// refinement the unknown was made under: a branch that learned `a` is
/// `.Zero` has ended by now, and `a <= b` has one value there alone.
pub(crate) fn one_value(check: &mut Elaborator<'_>, open: ValueOpen<'_>) -> Elab<bool> {
    let (only, solved) = luminus_rules::Typing::in_scope_of(check, open.unknown, |check| {
        let only = check.one_value(open.type_);
        let solved = match only {
            Ok(Some(only)) => check
                .solve_to(open.unknown, only, None)
                .map(|solved| solved.is_ok()),
            _ => Ok(false),
        };
        (only, solved)
    })
    .map_err(|wrong| blame(check, wrong.into(), open.at))?;
    match only {
        Ok(Some(_)) => Ok(solved?),
        Ok(None) | Err(Refusal::Stuck(_)) => Ok(false),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
            Err(blame(check, wrong.into(), open.at))
        }
    }
}

/// The stage of the table of instances (`instances.rs`, `from_table`),
/// in the scope and under the refinement the unknown was made in, before
/// any hypothesis or decider.
pub(crate) fn from_table(
    check: &mut Elaborator<'_>,
    by: &ByStages,
    open: ValueOpen<'_>,
) -> Elab<bool> {
    let filled = in_own_scope(check, open.unknown, |check, _| {
        crate::instances::from_table(check, by, open.unknown, open.type_)
    });
    filled
        .map_err(Stop::from)
        .and_then(|filled| filled)
        .map_err(|stop| blame(check, stop, open.at))
}

/// The stage of a default: the equation of the binder with it, a
/// comparison as any. Where its value reads an unknown the binder's scope
/// cannot write yet, it waits on that unknown and is taken up once it is
/// solved (`language/syntax.md`, Defaults).
pub(crate) fn default(check: &mut Elaborator<'_>, open: ValueOpen<'_>) -> Elab<()> {
    let (Purpose::Binder {
        default: Some(default),
        ..
    }
    | Purpose::Token {
        default: Some(default),
        ..
    }) = open.role
    else {
        return Err(Wrong::Malformed.into());
    };
    let (unknown, at) = (open.unknown, open.at);
    let place = crate::elaboration::unknowns(check).entry(unknown).place;
    // Read and compared in the unknown's scope, under its refinement.
    in_own_scope(check, unknown, |check, _| {
        let binder = check.unknown_read_here(unknown)?;
        compare(check, default, binder, place)
    })
    .map_err(Stop::from)
    .and_then(|compared| compared)
    .map_err(|stop| blame(check, stop, at))
}

/// That the walk stands where an unknown was made (`in_own_scope`). A
/// stage that reads the hypotheses or the locals of a scope to decide an
/// unknown takes one, so it reads that unknown's scope and no other.
pub(crate) struct Own {
    unknown: Unknown,
}

impl Own {
    /// The unknown whose scope the walk stands in.
    pub(crate) fn unknown(&self) -> Unknown {
        self.unknown
    }
}

/// Runs a stage that decides an unknown where it was made, its `Standing`.
/// Its statement ends in another scope: one that a branch, a body or a
/// loop closed since left, or one with names bound in front of the
/// statement after the unknown was made. A name of those is none of its
/// scope, and a value found through it may read what the unknown cannot
/// stand on: the result of a loop, bound in front of the statement the
/// loop is the value of, taken as the proof of a hole inside the loop's
/// own body is a call of the loop that does not go down. It runs under
/// the refinement the unknown was made under, which the rules put in
/// force (`Check::in_scope_of`). The only maker of an `Own`. O(the
/// binders between the two scopes), none where the walk stands there
/// already.
pub(crate) fn in_own_scope<'s, T>(
    check: &mut Elaborator<'s>,
    unknown: Unknown,
    stage: impl FnOnce(&mut Elaborator<'s>, &Own) -> T,
) -> Result<T, Wrong> {
    let own = Own { unknown };
    let standing = crate::elaboration::standing_of(check, unknown);
    let here = check.elaboration.standing(check.writer().environment_now());
    if here.scope == standing.scope
        && here.environment == standing.environment
        && (here.self_value, here.self_type) == (standing.self_value, standing.self_type)
    {
        // The writer stands there already: the rules put the unknown's
        // refinement in force, and the parts in work are its own.
        return luminus_rules::Typing::in_scope_of(check, unknown, |check| stage(check, &own));
    }
    crate::elaboration::where_entry_stands(
        check,
        (unknown, crate::elaboration::Parts::Apart),
        |check| stage(check, &own),
    )
}

/// Whether the decisions of proofs answer for an unknown of a role: a
/// `_`, and a binder left out with no default, which its default answers
/// for otherwise.
pub(crate) fn decides(role: &Purpose) -> bool {
    // A fact a call left to the search that no fact in scope answers,
    // once what its type waited on is fixed, is decided as a binder
    // left out is.
    matches!(
        role,
        Purpose::Hole { .. } | Purpose::Binder { default: None, .. } | Purpose::Token { .. }
    )
}
