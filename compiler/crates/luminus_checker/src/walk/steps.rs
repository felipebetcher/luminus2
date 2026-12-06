//! A part of the source whose walk waits on an unknown.
//!
//! Some steps of the walk read the head of a type: a lambda, a
//! constructor and a tuple read the type expected of them, a field, a
//! call and a `match` read the type of the value they take, an operator
//! reads the type of its operands where none is known, and a type written
//! reads its own type, which must be a sort. Where that
//! head is an unknown the step cannot go on, and nothing is wrong: a later
//! argument, or the type expected of the call, may solve it. The step is
//! then kept as a `Walk`, and an unknown stands for its term, so that
//! everything after it goes on.
//!
//! A step waits before its rule begins, never inside it: a rule is a
//! function on the thread's stack, and by the time it meets an unknown it
//! cannot read it has written terms, counted uses and solved unknowns.
//! So each step that can meet one asks first for the head it reads
//! (`Check::waits_on`), as `match_on` asks the type of its scrutinee and
//! the head of its value.
//!
//! A walk holds the step with the parts already walked, and where it
//! stood: the scope, the environment, and the place in the log of the
//! count of uses (`luminus_rules`, `log.rs`). Taking it up goes on from
//! the step, so no part is walked twice and no use is counted twice; its
//! term is the solution of the unknown that stood for it. A step that
//! still waits when it is taken up is kept again, on the unknown it now
//! waits on, and the first unknown is solved to the second. A comparison
//! may have solved the unknown that stood for the term while the step
//! waited: the term is then that value, so the two are compared, as
//! Agda makes the term checked equal to the meta of the problem taken up
//! and the zoo's `retryCheck` unifies them (`solved_meanwhile`).
//!
//! A walk hangs on the list of the unknown it waits on, as a comparison
//! that waits does (`luminus_checker_asking`, `unify.rs`), so solving an unknown wakes what waits on
//! it and nothing else. This is the blocked problem of Agda
//! (`postponeTypeCheckingProblem` in `TypeChecking/MetaVars.hs`: a closure
//! of the problem, a blocker, and an unknown for the term) and of
//! Kovács's elaboration-zoo (`06-first-class-poly`, `retryCheck`), with
//! the list of an attributed variable in place of a scan of what sleeps.
//! Lean 4 keeps the syntax and checks it again from its start
//! (`resumePostponed` in `Stopping/SyntheticMVars.lean`), which here would
//! walk and count a part twice.
//!
//! A step that waits where code runs may write in front of its
//! statement once it is walked, a move, a call that gives a new value, a
//! constant, and terms are written around where it stood meanwhile. So a
//! place is kept for it in front of the statement in work when it is kept
//! (`luminus_checker_tokens`, `waiting.rs`, `reserve_place`), and the part
//! is the first name of that place: what the statement is, a binding of
//! the part or a new value, is decided when the walk is taken up, and
//! nothing can have opened the value of an unknown that has none. A step
//! that ends its path writes in front of itself (`in_its_place`).
//!
//! A walk is taken up only between comparisons, never inside one that may
//! be given up, so nothing undoes a walk.
//!
//! Where its statement ends a part that waits may choose for itself: a
//! tuple makes its own type, and a lambda whose type is known at its head
//! takes its binders with what is left open; where its definition ends a
//! number is decided. What it chose is a value (`Chosen`), made once of
//! the walk and walked by the rule of its form, which has no way to wait
//! again on what it waited on: taken up so, a part never waits again, and
//! the loop over the walks of a statement ends.
//!
//! Time: O(1) to keep a walk, O(1) to wake it, and to take it up the
//! binders between the scope it stood in and the scope it is taken up
//! from (`CheckerState::move_to`), nothing where it stood in a scope still
//! open around that one. Space: one entry for each walk kept.

use crate::calls::call::call;
use crate::construction::tuples::tuple_of_its_fields;
use crate::patterns::matches::match_on;
use crate::places::operand::project;
use crate::walk::entries::check_against;
use crate::walk::layer::Walking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::unknowns::{Waiting, Waits};
use luminus_checker_tokens::checked::checked;
use luminus_checker_tokens::layer::ReachesTokens;
use luminus_checker_tokens::waiting::TokensStep;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::{At, Place};
use luminus_reduced::{Children, FunctionWritten, LiteralKind, Name, Node, TypeSource};
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Expected, Nesting, Refusal, Subject, Typed};

/// A step of the walk that reads the head of a type, with what it was
/// given.
pub(crate) enum Step<'s> {
    /// An expression against the type expected of it.
    Check { node: Node, expected: Expected },
    /// A field of a value that is walked.
    Project {
        value: Typed,
        subject: Subject,
        name: Name,
    },
    /// A call of a function that is walked.
    Call {
        node: Node,
        function: Typed,
        subject: Subject,
        entries: Children<'s>,
    },
    /// A `match` on a scrutinee that is walked and whose statement is
    /// settled: its term, its type and its value.
    Match {
        node: Node,
        scrutinee: Node,
        branches: Children<'s>,
        value: crate::statement_end::ends::Settled<crate::patterns::matches::Scrutinee>,
        expected: Expected,
    },
    /// An end of a `match` whose ends meet, which gives its value or its
    /// tuple once the meeting is decided (`meetings.rs`).
    Meet {
        node: Node,
        given: crate::meetings::meeting::Given,
        expected: Expected,
    },
    /// A call of a loop, a path of its head, which is the call of the
    /// loop's join point once the head is decided (`luminus_checker_asking`, `heads.rs`).
    Turn {
        node: Node,
        head: usize,
        path: usize,
        entries: Children<'s>,
        expected: Expected,
    },
    /// A type walked whose own type waits, which must be a sort
    /// (`expression.rs`, `sort_waits`), against the sort its placeholder
    /// is of.
    Type {
        node: Node,
        part: Typed,
        expected: Expected,
    },
    /// A call of a loop with no head, a jump, whose join point's result
    /// has a class not found yet (`loops.rs`, `jumped`): its join point,
    /// written variables and what it carries.
    Jump {
        node: Node,
        join: luminus_rules::Local,
        written: Vec<&'s str>,
        carried: Vec<luminus_checker_asking::heads::Handed<'s>>,
        entries: Children<'s>,
        expected: Expected,
    },
    /// An end of a block with no value, of the type of the environment
    /// of its lambda, which waits for that environment to close
    /// (`statements.rs`, `block_value`; `environment.rs`).
    End { node: Node, expected: Expected },
    /// `decide(P)` with `P` walked, the head of which waits
    /// (`decide.rs`, `decided_of`).
    Decide {
        node: Node,
        proposition: luminus_rules::Value,
    },
    /// The rest of a path read from a value of a type that waits, from a
    /// `.dereference` on (`places.rs`, `read_from_value`): the value and
    /// the steps from there.
    Path {
        node: Node,
        value: Typed,
        rest: Vec<luminus_reduced::Step>,
    },
    /// An operator of two operands walked, one of a type that waits
    /// (`operators.rs`, `waits`).
    Operate {
        node: Node,
        spelling: luminus_checker_state::operations::Spelling<'s>,
        operated: crate::operators::operation::Operated,
        operands: [luminus_checker_asking::operands::Operand; 2],
        expected: Expected,
    },
}

/// A walk that waits on an unknown, kept by the walk (`Walking::keep`)
/// and taken up where its placeholder was made: its step, a call or a
/// `match` the name of a statement reserved in front of the one in work,
/// since it may give a new value. O(1).
pub(crate) fn postpone<'s>(
    check: &mut Walking<'s>,
    step: Step<'s>,
    type_: Option<Expected>,
    on: Unknown,
    at: At,
) -> Stopping<Typed> {
    // A step that ends its path has nothing after it: it writes in
    // front of itself where it is taken up (`in_its_place`). Any other
    // has a place kept in front of its statement, named as written.
    let statement = check.state.statement();
    let in_front = match &step {
        Step::Call { node, .. }
        | Step::Match { node, .. }
        | Step::Check { node, .. }
        | Step::Type { node, .. }
        | Step::Decide { node, .. }
        | Step::Path { node, .. }
        | Step::Operate { node, .. } => Some((
            luminus_checker_report::written::as_written(statement, *node),
            Some(*node),
        )),
        Step::Project { name, .. } => Some((format!(".{}", statement.text(*name)), None)),
        Step::Meet { .. } | Step::Turn { .. } | Step::Jump { .. } | Step::End { .. } => None,
    };
    let (typed, postponed) =
        luminus_checker_tokens::waiting::postponed(check, (step, in_front), type_, at)?;
    let place = check.state.place(at);
    let index = check.keep_walk(postponed);
    luminus_checker_state::checker::unknowns(check)
        .wait_walk(on, Waiting::new(Waits::Walk(index), place));
    Ok(typed)
}

/// A step taken up: of the walk, or of the search for tokens, which the
/// walk takes up in turn with its own (`Waits::Tokens`).
enum Taken<'s> {
    Walk(Step<'s>),
    Tokens(TokensStep),
}

/// What a part that waits does for itself where its statement or its
/// definition ends, decided once, by `chooses` or `decided`, of the walk
/// it names, and taken up with that decision (`take_up_chosen`). Each
/// choice is walked by the rule of its form itself, never by
/// `check_against`, whose form may wait again: so a part taken up at an
/// end cannot wait again on what it waited on, and the loop of the end of
/// a statement, which takes up every walk that chooses, ends.
pub(crate) struct Chosen {
    kept: u32,
    choice: Choice,
}

#[derive(Clone, Copy)]
enum Choice {
    /// A tuple whose type nothing gave makes its own.
    OwnTuple,
    /// A lambda whose type is known at its head by then: its binders are
    /// of what is left open (`functions.rs`).
    Lambda,
    /// A number whose type nothing gave, where its definition ends.
    Number,
    /// An operator on operands whose type nothing gave, where its
    /// definition ends: they are numbers.
    Operate,
}

/// Takes up a walk that chose for itself at an end, and then what that
/// wakes (`drain`).
pub(crate) fn take_up_chosen(check: &mut Walking<'_>, chosen: Chosen) -> Stopping<()> {
    take_up_alone(check, chosen.kept, Some(chosen.choice))?;
    drain(check)
}

/// Takes up what was woken, of every layer, until nothing is
/// (`drain_since`).
pub(crate) fn drain(check: &mut Walking<'_>) -> Stopping<()> {
    drain_since(check, 0).map(|_| ())
}

/// Takes up what was woken, as `drain`, and whether a walk or a step
/// was taken up: where a stage solved what it waited on, the end it
/// stood at runs the stages again for what it made (`ends.rs`,
/// `stages_and_woken`).
pub(crate) fn drained(check: &mut Walking<'_>) -> Stopping<bool> {
    drain_since(check, 0)
}

/// Takes up what was woken since `mark` (`Unknowns::woken_so_far`), and
/// what that wakes, of every layer: a walk here, the rest by the layer
/// below (`luminus_checker_tokens`, `stages.rs`, `taken_up`). Only the walk takes up a walk,
/// at its own points: where a part is walked (`expression.rs`,
/// `infer` and `check_against`) and where a statement, a block or a
/// definition ends. What was woken before `mark` is left to whoever is
/// taking it up further out. A walk taken up drains all that is woken
/// once it is done (the mark goes back to the first woken), so from the
/// first one on, the loop reads from the first woken: one loop, and no
/// level of the stack for each walk taken up. Where the run holds what is
/// woken to the end of the statement, nothing is taken up here.
/// O(the steps taken up) beside what each costs.
pub(crate) fn drain_since(check: &mut Walking<'_>, mark: usize) -> Stopping<bool> {
    let woken = check.limits().tuning.woken;
    if luminus_checker_state::checker::unknowns(check).holds_woken(woken) {
        return Ok(false);
    }
    let mut taken = false;
    let mut mark = mark;
    while let Some(kept) = luminus_checker_state::unknowns::next_ready(
        check,
        mark,
        woken,
        luminus_checker_state::unknowns::TakenUpBy::Walk,
    ) {
        // A step that still waits on what it reads is kept on it, in its
        // place, and taken up once that is solved: taken up now, it would
        // wait again inside its place.
        if let Waits::Tokens(index) = luminus_checker_state::checker::step(check, kept).what
            && let Some(on) = check.tokens().waits_still(index)
        {
            luminus_checker_state::checker::unknowns(check).wait(on, kept);
            continue;
        }
        match luminus_checker_state::checker::step(check, kept).what {
            // A walk taken up may solve what wakes the next, which is
            // taken up after it, before anything woken earlier.
            Waits::Walk(_) | Waits::Tokens(_) => {
                check.nested(|check| take_up_alone(check, kept, None))?;
                mark = 0;
            }
            Waits::Owed(..) | Waits::Kind(_) | Waits::Stages { .. } | Waits::Done => {
                luminus_checker_tokens::stages::taken_up(check, kept)?
            }
        }
        taken = true;
    }
    Ok(taken)
}

/// A part walked ends: what its walk woke since `mark` is taken up, held
/// or not, as at the end of a statement, so whoever reads its value next
/// reads no part of it still open that could go on. A `match` that read
/// an operand still open would wait, and one taken up after the loop
/// around it went on no longer stands in that loop.
pub(crate) fn part_ends(check: &mut Walking<'_>, mark: usize) -> Stopping<()> {
    luminus_checker_asking::unify::at_an_end(check, |check| drain_since(check, mark).map(|_| ()))
}

/// Takes up a walk: its step goes on where it stood, or what it chose at
/// an end is walked, and its term solves the unknown that stood for it.
// tidy(decides typing_resumed): a step kept with the place it stood in, taken up there
fn take_up_alone<'s>(check: &mut Walking<'s>, kept: u32, chosen: Option<Choice>) -> Stopping<()> {
    let waiting = luminus_checker_state::checker::unknowns(check).step_mut(kept);
    let at = waiting.place;
    let what = match waiting.what {
        Waits::Walk(index) => Waits::Walk(index),
        Waits::Tokens(index) => Waits::Tokens(index),
        Waits::Owed(..) | Waits::Kind(_) | Waits::Stages { .. } | Waits::Done => return Ok(()),
    };
    waiting.what = Waits::Done;
    let walk = match what {
        Waits::Walk(index) => check.take_walk(index).map(|kept| kept.map(Taken::Walk)),
        Waits::Tokens(index) => check
            .tokens()
            .take_step(index)
            .map(|kept| kept.map(Taken::Tokens)),
        Waits::Owed(..) | Waits::Kind(_) | Waits::Stages { .. } | Waits::Done => None,
    };
    let Some(walk) = walk else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // A call of a loop ends its path: no statement binds what it gives.
    let jump = matches!(
        walk.step,
        Taken::Walk(Step::Turn { .. } | Step::Jump { .. })
    );

    // Terms were written around where the walk stood: nothing is bound
    // in front from it. What the branches around it learned is in force
    // again, as the rules kept it with the placeholder and the walk.
    let there = (
        walk.placeholder,
        luminus_checker_state::checker::Parts::Kept,
    );
    let place = walk.place.as_ref().map(|place| {
        let (expected, node, text) = place.written_as();
        (expected, node, text.to_owned())
    });
    let resumed = luminus_checker_state::checker::where_entry_stands(check, there, |check| {
        let stands_at = walk.later.stands_at();
        luminus_rules::Typing::resumed(check, walk.later, walk.step, |check, step| {
            // Moves, and the tokens a call of a loop is given, are found
            // where their request stood: the search reads the path to
            // there, not to where the body of the loop ended.
            let where_requested = matches!(
                step,
                Taken::Tokens(TokensStep::Moves(_))
                    | Taken::Walk(Step::Turn { .. } | Step::Jump { .. })
            );
            let take_up = |check: &mut Walking<'s>| {
                in_its_place(check, step, chosen, place).map(|typed| check.taken_up(typed))
            };
            let standing = luminus_checker_state::path_index::StandingAt(stands_at);
            luminus_structures::setting::with(check, where_requested.then_some(standing), take_up)
        })
    });
    let (outcome, gave) = match resumed.and_then(|resumed| resumed) {
        Ok(resumed) => resumed,
        Err(wrong) => return Err(blame(check, wrong.into(), at)),
    };

    let typed = outcome.map_err(|stop| blame(check, stop, at))?;
    // What a statement reserved in front binds is decided now: its
    // sequence, and the functions around it, leaned on it until then.
    let raised = gave.verdict();
    match walk.place {
        Some(place) => crate::front::bound_in_front::settle(check, place.reservation, gave)?,
        // What a jump gives is the loop's, held where the loop gives it.
        None if jump => check.given_nowhere(gave, luminus_rules::Nowhere::Jump)?,
        // The call gives a new value: the statement that binds it must
        // know before its name is bound.
        None if raised != luminus_rules::Verdict::Term
            && walk.statement.is_some()
            && check
                .token_frames()
                .last::<luminus_checker_tokens::in_front::OpenStatement>()
                .map(|open| open.0)
                != walk.statement =>
        {
            return Err(check.state.error_found_by(
                Code::CannotInfer,
                "syntax.md#application",
                at,
                Message::new(
                    "the type of what is called here was not known when its statement ended, and the call takes or gives a value used once: write the type",
                ),
            ));
        }
        None if walk.statement.is_some() => check.walk_gives(gave)?,
        // No statement stood where the walk did: what it typed is a term,
        // or the rules refuse it.
        None => check.given_nowhere(gave, luminus_rules::Nowhere::Term)?,
    }
    // The part is written where the walk stood, under what its branches
    // learned: a function or a tuple is bound with its type, written
    // there (`luminus_rules`, `fill_unknown`), and its type is fitted to
    // the placeholder's, as the step that waited would have.
    let filled = luminus_rules::Typing::in_scope_of(check, walk.placeholder, |check| {
        if check.writer().solution(walk.placeholder).is_some() {
            solved_meanwhile(check, walk.placeholder, typed, at)
        } else {
            check
                .fill_unknown(walk.placeholder, typed)
                .map_err(Stop::from)
                .and_then(|fitted| luminus_checker_asking::unify::fitted_at(check, fitted, at))
        }
    });
    filled.map_err(|wrong| blame(check, wrong.into(), at))?
}

/// Walks a step taken up in the place kept for it where it stood, so
/// that what it writes in front stands where its statement stood, in
/// the order of the source: the block of the statement reserved for it
/// (`waiting.rs`, `place_written`). A step that ends its path, a call of a
/// loop or the end of a branch whose ends meet, has nothing after it:
/// what it writes in front stands in front of it, in a block whose value
/// it is (`in_front::body`), as it would stand in front of its
/// statement. Only a step that stood where nothing runs, or where no
/// statement stands, has no place: nothing is written in front of it.
fn in_its_place<'s>(
    check: &mut Walking<'s>,
    step: Taken<'s>,
    chosen: Option<Choice>,
    place: Option<(Expected, Option<Node>, String)>,
) -> Stopping<Typed> {
    let ends = step.ends_its_path();
    // The moves of a request give the token they name, a part apart.
    let apart = matches!(step, Taken::Tokens(TokensStep::Moves(_)));
    let walk = |check: &mut Walking<'s>| match chosen {
        None => step.go_on(check),
        Some(choice) => step.chosen(check, choice),
    };
    match (ends, place) {
        (Some(expected), _) => {
            luminus_checker_tokens::in_front::body(check, (expected, None), walk)
        }
        (None, Some((expected, node, text))) => luminus_checker_tokens::waiting::place_written(
            check,
            (expected, node, &text, apart),
            walk,
        ),
        (None, None) => crate::front::bound_in_front::closed(check, walk),
    }
}

/// The part a walk gave, where a comparison solved the unknown that
/// stood for it while the step waited: the part is of the unknown's type
/// (`unify::fits`), and is its value, which the rules compare with the
/// solution as they give the part up (`Check::given_for_solved`), what
/// either comparison leaves blocked owed and kept to be asked again. The
/// part's events stand where the walk stood (`Check::taken_up`), and its
/// term is the unknown's value. O(the two comparisons).
fn solved_meanwhile(
    check: &mut Walking<'_>,
    placeholder: Unknown,
    typed: Typed,
    at: Place,
) -> Stopping<()> {
    let Some(type_) = check.entry_type(placeholder) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    luminus_checker_asking::woken::fits(check, typed.type_(), type_, at)?;
    match check.given_for_solved(placeholder, typed) {
        Ok(fitted) => luminus_checker_asking::unify::fitted_at(check, fitted, at),
        Err(Refusal::Differs(wrong, differ)) if Refusal::Wrong(wrong).is_mismatch() => Err(
            luminus_checker_report::blame::mismatch(check, differ.found, differ.expected, at),
        ),
        Err(refusal) => Err(blame(check, refusal.into(), at)),
    }
}

impl<'s> Step<'s> {
    /// Walks what the step chose at an end (`Chosen`): the rule of its
    /// form, which does not wait on the type it waited on.
    fn chosen(self, check: &mut Walking<'s>, choice: Choice) -> Stopping<Typed> {
        let statement = check.state.statement();
        match (self, choice) {
            (Self::Check { node, expected }, Choice::OwnTuple) => {
                let entries = statement
                    .expression(node)
                    .tuple()
                    .ok_or(luminus_rules::Wrong::malformed())?;
                let typed = tuple_of_its_fields(check, node, entries)?;
                checked(check, node, typed, expected)
            }
            (Self::Check { node, expected }, Choice::Lambda) => {
                let (parameters, body) = match statement.expression(node).function() {
                    Some(FunctionWritten::Lambda { parameters, body }) => (parameters, body),
                    Some(FunctionWritten::Function { .. } | FunctionWritten::Type { .. })
                    | None => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                };
                crate::definitions::lifted::walked_lambda(check, node, parameters, body, expected)
            }
            (Self::Check { node, expected }, Choice::Number) => {
                let (kind, token) = statement
                    .expression(node)
                    .literal()
                    .ok_or(luminus_rules::Wrong::malformed())?;
                match kind {
                    LiteralKind::Number => {}
                    LiteralKind::Float | LiteralKind::String => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                }
                crate::operators::literals::number(check, node, token, Some(expected), true)
            }
            (
                Self::Operate {
                    node,
                    spelling,
                    operated,
                    operands,
                    expected,
                },
                Choice::Operate,
            ) => {
                let typed = crate::operators::operation::taken_up(
                    check, node, spelling, operated, operands, true,
                )?;
                checked(check, node, typed, expected)
            }
            _ => Err(luminus_rules::Wrong::malformed().into()),
        }
    }

    /// Goes on with the step: its part, of the type it finds where it
    /// was given none.
    fn go_on(self, check: &mut Walking<'s>) -> Stopping<Typed> {
        match self {
            Self::Check { node, expected } => check_against(check, node, expected),
            Self::Type {
                node,
                part,
                expected,
            } => checked(check, node, part, expected),
            Self::Project {
                value,
                subject,
                name,
            } => project(check, value, subject, name),
            Self::Decide { node, proposition } => {
                crate::operators::decide::decided_of(check, node, proposition)
            }
            // A part of its own, as the read of a path is where it is
            // walked (`expression.rs`, `infer`).
            Self::Path { node, value, rest } => luminus_rules::Typing::part(check, |check| {
                crate::places::place::read_from_value(check, node, value, rest)
            }),
            Self::Call {
                node,
                function,
                subject,
                entries,
            } => call(check, node, function, subject, (entries, None)),
            Self::Match {
                node,
                scrutinee,
                branches,
                value,
                expected,
            } => match_on(check, node, scrutinee, branches, value, expected),
            Self::Meet {
                node,
                given,
                expected,
            } => crate::meetings::meeting::give(check, node, given, expected),
            Self::Turn {
                node,
                head,
                path,
                entries,
                expected,
            } => {
                crate::loops::join_point::turned(check, node, (head, path, Some(entries)), expected)
            }
            Self::Jump {
                node,
                join,
                written,
                carried,
                entries,
                expected,
            } => crate::loops::join_point::jump_taken_up(
                check,
                node,
                (join, &written, &carried),
                entries,
                expected,
            ),
            // The parts reserved for the tokens the environment holds
            // woke with the end: they are walked first, so the search of
            // the end reads each token where its part stands, whatever
            // the order what woke is taken up in.
            Self::End { node, expected } => {
                drain(check)?;
                crate::blocks::block::block_value(check, node, None, Some(expected))
            }
            Self::Operate {
                node,
                spelling,
                operated,
                operands,
                expected,
            } => {
                let typed = crate::operators::operation::taken_up(
                    check, node, spelling, operated, operands, false,
                )?;
                checked(check, node, typed, expected)
            }
        }
    }
}

impl<'s> Taken<'s> {
    /// The type of a step that ends its path, where it is one.
    fn ends_its_path(&self) -> Option<Expected> {
        match self {
            Self::Walk(
                Step::Turn { expected, .. }
                | Step::Meet { expected, .. }
                | Step::Jump { expected, .. }
                | Step::End { expected, .. },
            ) => Some(*expected),
            Self::Walk(_) | Self::Tokens(_) => None,
        }
    }

    fn chosen(self, check: &mut Walking<'s>, choice: Choice) -> Stopping<Typed> {
        match self {
            Self::Walk(step) => step.chosen(check, choice),
            Self::Tokens(_) => Err(luminus_rules::Wrong::malformed().into()),
        }
    }

    fn go_on(self, check: &mut Walking<'s>) -> Stopping<Typed> {
        match self {
            Self::Walk(step) => step.go_on(check),
            Self::Tokens(step) => step.go_on(check),
        }
    }
}

/// What a part that waits chooses for itself where the end of its
/// statement comes: a tuple whose type nothing gave makes its own, and a
/// lambda whose type is known at its head by then, a function type,
/// takes its binders from it with what is left open (`functions.rs`).
/// Any other waits on.
pub(crate) fn chooses(check: &mut Walking<'_>, kept: u32) -> Stopping<Option<Chosen>> {
    let Waits::Walk(index) = luminus_checker_state::checker::step(check, kept).what else {
        return Ok(None);
    };
    let Some(&Step::Check { node, expected }) = check.walk_kept(index).map(|walk| &walk.step)
    else {
        return Ok(None);
    };
    let waits = check.waits_on(expected.type_())?.is_some();
    let choice = match check.state.statement().type_source(node) {
        TypeSource::Tuple if waits => Choice::OwnTuple,
        TypeSource::Lambda if !waits => Choice::Lambda,
        TypeSource::Named
        | TypeSource::Own
        | TypeSource::Constructor { .. }
        | TypeSource::Lambda
        | TypeSource::Hole
        | TypeSource::Literal { .. }
        | TypeSource::Tuple
        | TypeSource::List
        | TypeSource::Array
        | TypeSource::EndsIn
        | TypeSource::Arithmetic(_) => return Ok(None),
    };
    Ok(Some(Chosen { kept, choice }))
}

/// What a part that waits chooses for itself where its definition ends: a
/// number whose type nothing gave is decided, and so is an operator on
/// operands whose type nothing gave, which are numbers
/// (`language/values.md`, Literals).
pub(crate) fn decided(check: &Walking<'_>, kept: u32) -> Option<Chosen> {
    let Waits::Walk(index) = luminus_checker_state::checker::step(check, kept).what else {
        return None;
    };
    let choice = match &check.walk_kept(index)?.step {
        Step::Check { node, .. } => match check.state.statement().type_source(*node) {
            TypeSource::Literal { kind, .. } => match kind {
                LiteralKind::Number => Choice::Number,
                LiteralKind::Float | LiteralKind::String => return None,
            },
            TypeSource::Named
            | TypeSource::Own
            | TypeSource::Constructor { .. }
            | TypeSource::Lambda
            | TypeSource::Hole
            | TypeSource::Tuple
            | TypeSource::List
            | TypeSource::Array
            | TypeSource::EndsIn
            | TypeSource::Arithmetic(_) => return None,
        },
        Step::Operate { .. } => Choice::Operate,
        Step::Project { .. }
        | Step::Decide { .. }
        | Step::Path { .. }
        | Step::Type { .. }
        | Step::End { .. }
        | Step::Jump { .. }
        | Step::Call { .. }
        | Step::Match { .. }
        | Step::Meet { .. }
        | Step::Turn { .. } => return None,
    };
    Some(Chosen { kept, choice })
}
