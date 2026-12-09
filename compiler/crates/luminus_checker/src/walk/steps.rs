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
//! from (`Scope::move_to`), nothing where it stood in a scope still
//! open around that one. Space: one entry for each walk kept.

use crate::dispatch::taken_up::in_its_place;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, LiteralKind, Name, Node, PartWithEnds, TypeSource};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::{blame, wait_said};
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::unknowns::{TakenUp, Waiting, Waits};
use luminus_checker_state::waited::Ending;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::waits::waiting::{Postponed, TokensStep};
use luminus_diagnostics::{Code, Message};
use luminus_names::names::{At, Place};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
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
    /// settled: its term, its type and its value. `part` says it waits
    /// whole, before its ends write or meet (`matches.rs`,
    /// `split_postponed`): taken up, it is the part bound in front.
    Match {
        node: Node,
        scrutinee: Node,
        branches: Children<'s>,
        value: crate::statement_end::ends::Settled<crate::patterns::matches::Scrutinee>,
        expected: Expected,
        part: bool,
    },
    /// An end of a `match` whose ends meet, which gives its value or its
    /// tuple once the meeting is decided (`meetings.rs`).
    Meet {
        node: Node,
        given: crate::meetings::meeting::Given,
        expected: Expected,
    },
    /// An end of a meeting whose press waited on a part of a loop's head
    /// begun since the meeting began, read where it stood once the head
    /// is decided (`meetings.rs`, `met`).
    Leaves {
        node: Node,
        leaves: crate::meetings::meeting::Leaves,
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
    /// (`entries.rs`, `sort_waits`), against the sort its placeholder
    /// is of.
    Type {
        node: Node,
        part: Typed,
        expected: Expected,
    },
    /// A word walked where a `Natural` is expected, whose sign waits: it
    /// is read as a number once the sign is fixed (`operation.rs`,
    /// `read_as_number`).
    Word {
        node: Node,
        word: Typed,
        expected: Expected,
    },
    /// A call of a loop with no head, a jump, whose join point's result
    /// has a class not found yet (`jumps.rs`, `jumped`): its join point,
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
    /// (`block.rs`, `block_value`; `environment.rs`).
    End { node: Node, expected: Expected },
    /// `decide(P)` with `P` walked, the head of which waits
    /// (`decide.rs`, `decided_of`).
    Decide {
        node: Node,
        proposition: luminus_rules::Value,
    },
    /// The rest of a path read from a value of a type that waits, from a
    /// `.dereference` on (`place.rs`, `read_from_value`): the value and
    /// the steps from there.
    Path {
        node: Node,
        value: Typed,
        rest: Vec<luminus_abstract_syntax::Step>,
    },
    /// An operator of two operands walked, one of a type that waits
    /// (`waiting.rs`, `waits`).
    Operate {
        node: Node,
        spelling: luminus_checker_state::operations::Spelling<'s>,
        operated: crate::operators::waiting::Operated,
        operands: [luminus_checker_asking::operands::Operand; 2],
        expected: Expected,
    },
}

/// The walks that wait, a part of the walk's root: each at the index its
/// step in the unknowns names (`Waits::Walk`), none once taken up. A walk
/// kept inside an attempt given up goes with it; one taken up stays
/// taken (`Unknowns::mark_answered`). Marked by its length.
#[derive(Default)]
pub(crate) struct WalksKept<'s> {
    kept: Vec<Option<Postponed<Step<'s>>>>,
}

impl<'s> WalksKept<'s> {
    /// Whether the walk kept at `index` is an end of a path that waits on
    /// a part of a loop's head (`Step::Leaves`). O(1).
    pub(crate) fn leaves(&self, index: u32) -> bool {
        matches!(
            self.kept.get(index as usize),
            Some(Some(Postponed {
                step: Step::Leaves { .. },
                ..
            }))
        )
    }

    /// Keeps a walk that waits; its index. O(1).
    fn keep_walk(&mut self, postponed: Postponed<Step<'s>>) -> u32 {
        self.kept.push(Some(postponed));
        (self.kept.len() - 1) as u32
    }

    /// The walk kept at an index, until it is taken up.
    fn walk_kept(&self, index: u32) -> Option<&Postponed<Step<'s>>> {
        self.kept.get(index as usize).and_then(Option::as_ref)
    }

    /// Takes a walk kept, to take it up: a walk is taken up once, and an
    /// attempt given up does not give it back (`Unknowns::mark_answered`).
    fn take_walk(&mut self, index: u32) -> Option<Postponed<Step<'s>>> {
        self.kept.get_mut(index as usize).and_then(Option::take)
    }
}

impl luminus_structures::Part for WalksKept<'_> {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.kept.len()
    }

    fn keep(&mut self, _: usize) {}

    fn back(&mut self, mark: usize) {
        self.kept.truncate(mark);
    }
}

/// A walk that waits on an unknown, kept by the walk (`WalksKept`)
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
    let statement = check.checker.here.statement();
    let in_front = match &step {
        Step::Call { node, .. }
        | Step::Match { node, .. }
        | Step::Check { node, .. }
        | Step::Type { node, .. }
        | Step::Word { node, .. }
        | Step::Decide { node, .. }
        | Step::Path { node, .. }
        | Step::Operate { node, .. } => Some((
            luminus_checker_report::written::as_written(statement, *node),
            Some(*node),
        )),
        Step::Project { name, .. } => Some((format!(".{}", statement.text(*name)), None)),
        Step::Meet { .. }
        | Step::Leaves { .. }
        | Step::Turn { .. }
        | Step::Jump { .. }
        | Step::End { .. } => None,
    };
    // A call whose callee's type waits holds whatever its requests may
    // come to, until it is walked, and so does a `match` whose split
    // waits before its ends write or meet, of the requests of its arms
    // (`language/tokens.md`, A request that waits).
    let claims = matches!(step, Step::Call { .. } | Step::Match { part: true, .. });
    let (typed, postponed) = luminus_checker_tokens::waits::waiting::postponed(
        &mut check.tokens(),
        (step, in_front),
        type_,
        at,
    )?;
    if claims {
        luminus_checker_tokens::waits::waiting::claim_of_a_call(
            &mut check.tokens(),
            &postponed,
            on,
        );
    }
    let place = check.checker.here.place(at);
    let index = check.kept.keep_walk(postponed);
    luminus_checker_state::checker::unknowns(&mut check.checker)
        .wait_walk(on, Waiting::new(Waits::Walk(index), place));
    Ok(typed)
}

/// A step taken up: of the walk, or of the search for tokens, which the
/// walk takes up in turn with its own (`Waits::Tokens`).
pub(crate) enum Taken<'s> {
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
pub(crate) enum Choice {
    /// A tuple whose type nothing gave makes its own.
    OwnTuple,
    /// A lambda whose type is known at its head by then: its binders are
    /// of what is left open (`function.rs`).
    Lambda,
    /// A number whose type nothing gave, where its definition ends.
    Number,
    /// An operator on operands whose type nothing gave, where its
    /// definition ends: they are numbers.
    Operate,
    /// A `match` whose statement ends with the type expected of it still
    /// an unknown: that unknown is its motive (`language/syntax.md`,
    /// Refinement).
    Motive,
}

/// Takes up a walk that chose for itself at an end, and then what that
/// wakes (`drain`).
pub(crate) fn take_up_chosen(check: &mut Walking<'_>, chosen: Chosen) -> Stopping<()> {
    let at = luminus_checker_state::checker::step(&check.checker, chosen.kept).place;
    luminus_checker_state::unknowns::taken_up_at_an_end(check, chosen.kept, |check| {
        take_up_alone(check, chosen.kept, Some(chosen.choice))
    })
    .map_err(|stop| wait_said(&mut check.checker, stop, at))?;
    Ok(drain(check)?)
}

/// Takes up what was woken, of every crate, until nothing is
/// (`drain_since`).
pub(crate) fn drain(check: &mut Walking<'_>) -> Ending<()> {
    drain_since(check, 0).map(|_| ())
}

/// Takes up what was woken, as `drain`, and whether a walk or a step
/// was taken up: where a stage solved what it waited on, the end it
/// stood at runs the stages again for what it made (`ends.rs`,
/// `stages_and_woken`).
pub(crate) fn drained(check: &mut Walking<'_>) -> Ending<bool> {
    drain_since(check, 0)
}

/// Takes up what was woken since `mark`, and what that wakes, of every
/// crate (`unknowns::drain_since`): a walk here, the rest by the crate
/// below (`luminus_checker_tokens`, `stages.rs`, `taken_up`). Only the
/// walk takes up a walk, at its own points: where a part is walked
/// (`entries.rs`, `infer` and `check_against`) and where a statement, a
/// block or a definition ends. Each step taken up says a wait it meets at
/// its own place, so none leaves the drain. O(the steps taken up) beside
/// what each costs.
fn drain_since(check: &mut Walking<'_>, mark: usize) -> Ending<bool> {
    luminus_checker_state::unknowns::drain_since(
        check,
        mark,
        luminus_checker_state::unknowns::TakenUpBy::Walk,
        |check, kept| {
            // A step that still waits on what it reads is kept on it, in
            // its place, and taken up once that is solved: taken up now,
            // it would wait again inside its place.
            if let Waits::Tokens(index) =
                luminus_checker_state::checker::step(&check.checker, kept).what
                && let Some(on) = check.tokens.waits_still(index, &check.checker.rules)
            {
                luminus_checker_state::checker::unknowns(&mut check.checker).wait(on, kept);
                return Ok(TakenUp::Kept);
            }
            match luminus_checker_state::checker::step(&check.checker, kept).what {
                // A walk taken up may solve what wakes the next, which is
                // taken up after it, before anything woken earlier.
                Waits::Walk(_) | Waits::Tokens(_) => {
                    let at = luminus_checker_state::checker::step(&check.checker, kept).place;
                    check
                        .nested(|check| take_up_alone(check, kept, None))
                        .map_err(|stop| wait_said(&mut check.checker, stop, at))?;
                    Ok(TakenUp::Walk)
                }
                Waits::Owed(..) | Waits::Kind(_) | Waits::Stages { .. } | Waits::Done => {
                    luminus_checker_tokens::waits::stages::taken_up(&mut check.tokens(), kept)?;
                    Ok(TakenUp::Step)
                }
            }
        },
    )
}

/// A part walked ends: every step woken is taken up, held or not, as at
/// the end of a statement, so whoever reads its value next reads no part
/// of it still open that could go on. A `match` that read an operand
/// still open would wait, and one taken up after the loop around it went
/// on no longer stands in that loop. What woke before the part is taken
/// too, each step in its turn by its key in the order written
/// (`unknowns::drain_since`), and none below the floor of the innermost
/// attempt, which keeps what woke before it for the end outside it.
pub(crate) fn part_ends(check: &mut Walking<'_>) -> Ending<()> {
    luminus_checker_asking::unify::at_an_end(check, drain)
}

/// Takes up a walk: its step goes on where it stood, or what it chose at
/// an end is walked, and its term solves the unknown that stood for it.
/// Whoever takes it up says a wait it meets at its place (`wait_said`),
/// where the walk stood, not at the part that drained.
// tidy(decides typing_resumed): a step kept with the place it stood in, taken up there
fn take_up_alone<'s>(check: &mut Walking<'s>, kept: u32, chosen: Option<Choice>) -> Stopping<()> {
    let waiting = luminus_checker_state::checker::unknowns(&mut check.checker).step_mut(kept);
    let at = waiting.place;
    let what = match waiting.what {
        Waits::Walk(index) => Waits::Walk(index),
        Waits::Tokens(index) => Waits::Tokens(index),
        Waits::Owed(..) | Waits::Kind(_) | Waits::Stages { .. } | Waits::Done => return Ok(()),
    };
    waiting.what = Waits::Done;
    let walk = match what {
        Waits::Walk(index) => check
            .kept
            .take_walk(index)
            .map(|kept| kept.map(Taken::Walk)),
        Waits::Tokens(index) => check
            .tokens()
            .tokens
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
    let mut term_given = None;
    let resumed = luminus_checker_state::checker::where_entry_stands(check, there, |check| {
        let stands_at = walk.later.stands_at();
        let placeholder = walk.placeholder;
        luminus_checker_tokens::waits::waiting::walked(check, placeholder, |check| {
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
                    in_its_place(check, (step, chosen), place, &mut term_given)
                        .map(|typed| check.typing().taken_up(typed))
                };
                let standing = luminus_checker_state::path_index::StandingAt(stands_at);
                luminus_structures::setting::with(
                    check,
                    where_requested.then_some(standing),
                    take_up,
                )
            })
        })
    });
    let (outcome, gave) = match resumed.and_then(|resumed| resumed) {
        Ok(resumed) => resumed,
        Err(wrong) => return Err(blame(&mut check.checker, wrong.into(), at)),
    };

    let typed = outcome.map_err(|stop| blame(&mut check.checker, stop, at))?;
    // What a statement reserved in front binds is decided now: its
    // sequence, and the functions around it, leaned on it until then.
    let raised = gave.verdict();
    match walk.place {
        Some(place) => {
            crate::front::bound_in_front::settle(check, place.reservation, (gave, term_given))?;
        }
        // What a jump gives is the loop's, held where the loop gives it.
        None if jump => check
            .checker
            .rules
            .counting()
            .given_nowhere(gave, luminus_rules::Nowhere::Jump)?,
        // The call gives a new value: the statement that binds it must
        // know before its name is bound.
        None if raised != luminus_rules::Verdict::Term
            && walk.statement.is_some()
            && check
                .tokens
                .token_frames()
                .last::<luminus_checker_tokens::in_front::OpenStatement>()
                .map(|open| open.0)
                != walk.statement =>
        {
            return Err(check.checker.error_found_by(
                Code::CannotInfer,
                "syntax.md#application",
                at,
                Message::new(
                    "the type of what is called here was not known when its statement ended, and the call takes or gives a value used once: write the type",
                ),
            ));
        }
        None if walk.statement.is_some() => check.checker.rules.counting().walk_gives(gave)?,
        // No statement stood where the walk did: what it typed is a term,
        // or the rules refuse it.
        None => check
            .checker
            .rules
            .counting()
            .given_nowhere(gave, luminus_rules::Nowhere::Term)?,
    }
    // The part is written where the walk stood, under what its branches
    // learned: a function or a tuple is bound with its type, written
    // there (`luminus_rules`, `fill_unknown`), and its type is fitted to
    // the placeholder's, as the step that waited would have.
    let filled = luminus_rules::Typing::in_scope_of(check, walk.placeholder, |check| {
        if check
            .checker
            .rules
            .writer()
            .solution(walk.placeholder)
            .is_some()
        {
            solved_meanwhile(&mut check.asking(), walk.placeholder, typed, at)
        } else {
            check
                .checker
                .rules
                .writing()
                .fill_unknown(walk.placeholder, typed)
                .map_err(Stop::from)
                .and_then(|fitted| {
                    luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at)
                })
        }
    });
    filled.map_err(|wrong| blame(&mut check.checker, wrong.into(), at))?
}

/// The part a walk gave, where a comparison solved the unknown that
/// stood for it while the step waited: the part is of the unknown's type
/// (`unify::fits`), and is its value, which the rules compare with the
/// solution as they give the part up (`Check::given_for_solved`), what
/// either comparison leaves blocked owed and kept to be asked again. The
/// part's events stand where the walk stood (`Check::taken_up`), and its
/// term is the unknown's value. O(the two comparisons).
fn solved_meanwhile(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    placeholder: Unknown,
    typed: Typed,
    at: Place,
) -> Stopping<()> {
    let Some(type_) = check.checker.rules.converting().entry_type(placeholder) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    luminus_checker_asking::woken::fits(&mut check.asking(), typed.type_(), type_, at)?;
    match check
        .checker
        .rules
        .writing()
        .given_for_solved(placeholder, typed)
    {
        Ok(fitted) => luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at),
        Err(Refusal::Differs(wrong, differ)) if Refusal::Wrong(wrong).is_mismatch() => {
            Err(luminus_checker_report::blame::mismatch(
                check.checker,
                differ.found,
                differ.expected,
                at,
            ))
        }
        Err(refusal) => Err(blame(check.checker, refusal.into(), at)),
    }
}

impl<'s> Taken<'s> {
    /// The type of a step that ends its path, where it is one.
    pub(crate) fn ends_its_path(&self) -> Option<Expected> {
        match self {
            Self::Walk(
                Step::Turn { expected, .. }
                | Step::Meet { expected, .. }
                | Step::Leaves { expected, .. }
                | Step::Jump { expected, .. }
                | Step::End { expected, .. },
            ) => Some(*expected),
            Self::Walk(_) | Self::Tokens(_) => None,
        }
    }
}

/// What a part that waits chooses for itself where the end of its
/// statement comes: a tuple whose type nothing gave makes its own, and a
/// lambda whose type is known at its head by then, a function type,
/// takes its binders from it with what is left open (`function.rs`).
/// A `match` whose type expected is still an unknown takes it as its
/// motive (`matches.rs`, `match_checked`). Any other waits on.
pub(crate) fn chooses(check: &mut Walking<'_>, kept: u32) -> Stopping<Option<Chosen>> {
    let Waits::Walk(index) = luminus_checker_state::checker::step(&check.checker, kept).what else {
        return Ok(None);
    };
    let Some(&Step::Check { node, expected }) = check.kept.walk_kept(index).map(|walk| &walk.step)
    else {
        return Ok(None);
    };
    let waits = check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
        .is_some();
    let statement = check.checker.here.statement();
    let choice = match statement.type_source(node) {
        TypeSource::Tuple if waits => Choice::OwnTuple,
        TypeSource::Lambda if !waits => Choice::Lambda,
        TypeSource::EndsIn if waits && takes_a_motive(statement, node) => Choice::Motive,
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

/// Whether a part with ends is a `match`, which takes the type expected of
/// it as its motive, an unknown too. A block and a loop take no motive.
fn takes_a_motive(statement: luminus_abstract_syntax::Statement<'_>, node: Node) -> bool {
    match statement.expression(node).part_with_ends() {
        Some(PartWithEnds::Match { .. }) => true,
        Some(PartWithEnds::Block { .. } | PartWithEnds::Loop { .. }) | None => false,
    }
}

/// What a part that waits chooses for itself where its definition ends: a
/// number whose type nothing gave is decided, and so is an operator on
/// operands whose type nothing gave, which are numbers
/// (`language/values.md`, Literals).
pub(crate) fn decided(check: &Walking<'_>, kept: u32) -> Option<Chosen> {
    let Waits::Walk(index) = luminus_checker_state::checker::step(&check.checker, kept).what else {
        return None;
    };
    let choice = match &check.kept.walk_kept(index)?.step {
        Step::Check { node, .. } => match check.checker.here.statement().type_source(*node) {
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
        | Step::Word { .. }
        | Step::End { .. }
        | Step::Jump { .. }
        | Step::Call { .. }
        | Step::Match { .. }
        | Step::Meet { .. }
        | Step::Leaves { .. }
        | Step::Turn { .. } => return None,
    };
    Some(Chosen { kept, choice })
}
