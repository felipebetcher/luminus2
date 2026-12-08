//! The ways a reader goes on past a wait (`checker.rs`, `Stop`, A wait is
//! no answer). A step that meets an unknown not solved yet gives a wait:
//! `Stop::Waits`, the rules' `Refusal::Stuck`, an `Escape::Waits`. A place
//! that reads one says why by the way it calls, and no longer matches the
//! wait itself:
//!
//! - `keeping`: it keeps the work where it stopped, or hands the unknown to
//!   the place that keeps it (`AnswerOrWait`).
//! - `passing_wait_up`: it sets the wait apart from the rest, and the wait
//!   passes up unchanged.
//! - `none_where_made_since`: a wait on an unknown made since a mark waits
//!   on nothing that outlives the attempt, which it checks; other waits
//!   pass up.
//! - `answered_for_good`: later knowledge cannot change the answer, for the
//!   reason named (`ForGood`).
//! - `read_again_by`: the way taken reads the same unknown and waits
//!   itself (`Reader`). It is a promise, checked where the statement
//!   ends: the unknown has its value, or a step made since waits on it
//!   (`unknowns.rs`, `promises_broken`).
//! - `answered_at`: a boundary the text names (`Juncture`).
//! - `answered_in_order_written`: the type as it stands where the walk
//!   reads it in the order written (`language/syntax.md`, Application, Read
//!   where it stands). It checks that reason: met inside a step taken up
//!   out of its turn, where the answer would follow the order of the work,
//!   the wait is a fault of the compiler (`unknowns.rs`, `out_of_turn`).
//! - `owed`: answered now, and checked later by what is named (`Later`).
//!
//! No way answers now with nothing to check it later: a wait read as an
//! answer has one of these reasons, or is pressed at a boundary
//! (`luminus_checker_tokens`, `stages.rs`, `pressed`).
//!
//! Each way is over a `Result` whose error may wait, and over such an
//! error alone, whose answer is none (`Infallible`). What is left of the
//! error once its wait is apart holds no wait by its type (`Ended`,
//! `Unwritten`, `Refused`), so a reader of it names none. Agda reads past
//! a `Blocked` value only by `ignoreBlocking`, named; these are the names
//! here, one for each reason. Time: O(1) each.

use crate::checker::{Checker, Refused, Rejection, Stop, Where};
use luminus_diagnostics::{Code, Message};
use luminus_rules::terms::Unknown;
use luminus_rules::{Escape, Refusal, Wrong};
use std::convert::Infallible;

/// A stop that is no wait: the diagnostic is written, or a rule refused.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub enum Ended {
    Reported,
    Refusal(Refused),
}

/// What a step whose wait cannot leave it ends in: an answer, or an end
/// that is no wait (`luminus_checker_state`, `unknowns.rs`, `drain_since`).
pub type Ending<T> = Result<T, Ended>;

impl From<Wrong> for Ended {
    fn from(wrong: Wrong) -> Self {
        Self::Refusal(wrong.into())
    }
}

impl From<crate::checker::Reported> for Ended {
    fn from(_: crate::checker::Reported) -> Self {
        Self::Reported
    }
}

impl From<Ended> for Stop {
    fn from(ended: Ended) -> Self {
        match ended {
            Ended::Reported => Self::Reported,
            Ended::Refusal(refused) => Self::Refusal(refused),
        }
    }
}

/// A writing that escaped, as the rules answer it (`Escape`), its wait
/// apart.
#[derive(Clone, Copy, Debug)]
pub enum Unwritten {
    Wrong(Wrong),
    OutOfScope,
    Occurs,
    OtherType,
}

impl From<Refusal> for Stop {
    fn from(refusal: Refusal) -> Self {
        match refusal.keeping() {
            Err(refused) => Self::Refusal(refused),
            Ok(AnswerOrWait::Waits(on)) => crate::checker::waits(on),
        }
    }
}

/// Why an answer read past a wait stands whatever the unknown comes to.
#[derive(Clone, Copy)]
pub enum ForGood {
    /// It picks which error is said, and the check against the type
    /// expected decides either way.
    MessageOnly,
    /// Both answers do the same.
    AnswersAlike,
    /// What it reads stands in a statement that failed, and said why.
    ErrorSaid,
    /// Forgetting what turns out empty loses nothing.
    LosesNothing,
    /// A claim blocks at an address not proved apart, whatever its type
    /// comes to (`language/tokens.md`).
    BlocksUntilProvedApart,
    /// An unknown in the type expected of a `match` holds no occurrence of
    /// its scrutinee (`language/syntax.md`, Refinement).
    NoOccurrenceInAnUnknown,
}

/// The reader the way taken goes to, which reads the same unknown and
/// waits on it itself. Where the statement ends, the unknown has its
/// value or a step made since waits on it; otherwise the wait was lost,
/// a fault of the compiler (`unknowns.rs`, `promises_broken`).
#[derive(Clone, Copy)]
pub enum Reader {
    /// The two are compared, which waits where it must.
    Comparison,
    /// The projection reads the same type.
    Projection,
    /// The search reads it where it runs.
    Search,
    /// The rule reads it again where the statement is written.
    Rule,
}

/// A boundary the text names, where what a step reads must be known
/// (`language/syntax.md`, Unification, Where paths meet; `language/tokens.md`,
/// A request that waits). The stages force only at one of them
/// (`luminus_checker_tokens`, `Boundary`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Juncture {
    StatementEnds,
    DefinitionEnds,
    BlockEnds,
    PathsMeet,
    ClaimRead,
    /// A reading of what a statement decides for the rest of its block.
    ForTheBlock,
}

/// What checks later an answer given now past a wait.
#[derive(Clone, Copy)]
pub enum Later {
    /// The rules judge the class once it is known.
    ClassJudged,
    /// The stages or the search ask it again where its statement ends.
    StatementEnds,
}

/// What a reader keeps: the answer, or the unknown the step waits on, for
/// the work to be kept where it stopped (`Waited::keeping`).
#[derive(Clone, Copy, Debug)]
// tidy(keeps_wait): the wait a reader keeps, by the one way that names it (`keeping`)
pub enum AnswerOrWait<T> {
    Answer(T),
    Waits(Unknown),
}

/// The ways, over a result whose error may wait or over such an error.
pub trait Waited: Sized {
    type Answer;
    /// What the error is once its wait is apart.
    type Otherwise;
    /// The error, its wait in it.
    type Error;

    /// The answer, or the unknown the step waits on, for the work to be
    /// kept where it stopped.
    fn keeping(self) -> Result<AnswerOrWait<Self::Answer>, Self::Otherwise>;

    /// The answer or the rest of the error, the wait passed up.
    fn passing_wait_up(self) -> Result<Result<Self::Answer, Self::Otherwise>, Self::Error>;

    /// None where the step waits on an unknown made since `made`, which
    /// the attempt that made it takes back; a wait on an older one passes
    /// up.
    fn none_where_made_since(self, made: usize) -> Result<Option<Self::Answer>, Self::Error>;

    fn answered_for_good(self, _why: ForGood) -> Result<Option<Self::Answer>, Self::Otherwise> {
        none_where_waits(self.keeping())
    }

    /// None where it waits, and the claim that the way taken waits on
    /// that unknown too is recorded, to be checked where the statement
    /// ends (`unknowns.rs`, `promises_broken`).
    fn read_again_by(
        self,
        check: &mut Checker<'_>,
        _reader: Reader,
    ) -> Result<Option<Self::Answer>, Self::Otherwise> {
        Ok(match self.keeping()? {
            AnswerOrWait::Answer(answer) => Some(answer),
            AnswerOrWait::Waits(on) => {
                crate::unknowns::promised(check, on);
                None
            }
        })
    }

    fn answered_at(self, _at: Juncture) -> Result<Option<Self::Answer>, Self::Otherwise> {
        none_where_waits(self.keeping())
    }

    fn owed(self, _later: Later) -> Result<Option<Self::Answer>, Self::Otherwise> {
        none_where_waits(self.keeping())
    }

    /// None where it waits and the walk stands in the order written; a
    /// fault of the compiler at `at` where it waits inside a step taken
    /// up out of its turn.
    ///
    /// # Errors
    ///
    /// The rest of the error, and the fault.
    fn answered_in_order_written(
        self,
        check: &mut Checker<'_>,
        at: impl Where,
    ) -> Result<Option<Self::Answer>, Stop>
    where
        Stop: From<Self::Otherwise>,
    {
        match self.keeping()? {
            AnswerOrWait::Answer(answer) => Ok(Some(answer)),
            AnswerOrWait::Waits(_) if crate::unknowns::out_of_turn(check) => {
                Err(out_of_turn_fault(check, at))
            }
            AnswerOrWait::Waits(_) => Ok(None),
        }
    }
}

/// A wait read by the order written inside a step taken up out of its
/// turn: a fault of the compiler (LUS9003), said at `at`.
fn out_of_turn_fault(check: &mut Checker<'_>, at: impl Where) -> Stop {
    check.error(
        Code::CompilerFault,
        at,
        Message::new(
            "this reads what is not known yet inside a step taken up out of the order written, \
             where the answer would follow the order of the work: a fault of the compiler",
        ),
    )
}

fn none_where_waits<A, O>(kept: Result<AnswerOrWait<A>, O>) -> Result<Option<A>, O> {
    Ok(match kept? {
        AnswerOrWait::Answer(answer) => Some(answer),
        AnswerOrWait::Waits(_) => None,
    })
}

/// Each error that may wait is read once, here: its unknown, or what
/// else it is.
impl Waited for Stop {
    type Answer = Infallible;
    type Otherwise = Ended;
    type Error = Self;

    // tidy(waits stop_waits): the one place a way reads the checker's wait
    fn keeping(self) -> Result<AnswerOrWait<Infallible>, Ended> {
        match self {
            Stop::Waits(on) => Ok(AnswerOrWait::Waits(on)),
            Stop::Reported => Err(Ended::Reported),
            Stop::Refusal(refused) => Err(Ended::Refusal(refused)),
        }
    }

    fn passing_wait_up(self) -> Result<Result<Infallible, Ended>, Self> {
        passed_up(self)
    }

    fn none_where_made_since(self, made: usize) -> Result<Option<Infallible>, Self> {
        none_since(self, made)
    }
}

impl Waited for Refusal {
    type Answer = Infallible;
    type Otherwise = Refused;
    type Error = Self;

    // tidy(waits refusal_stuck): the one place the checker reads the rules' wait
    fn keeping(self) -> Result<AnswerOrWait<Infallible>, Refused> {
        match self {
            Refusal::Stuck(on) => Ok(AnswerOrWait::Waits(on)),
            Refusal::Wrong(wrong) => Err(Refused(Rejection::Wrong(wrong))),
            Refusal::Differs(wrong, differ) => Err(Refused(Rejection::Differs(wrong, differ))),
        }
    }

    fn passing_wait_up(self) -> Result<Result<Infallible, Refused>, Self> {
        passed_up(self)
    }

    fn none_where_made_since(self, made: usize) -> Result<Option<Infallible>, Self> {
        none_since(self, made)
    }
}

impl Waited for Escape {
    type Answer = Infallible;
    type Otherwise = Unwritten;
    type Error = Self;

    // tidy(waits escape_waits): the one place a way reads the wait of a writing
    fn keeping(self) -> Result<AnswerOrWait<Infallible>, Unwritten> {
        match self {
            Escape::Waits(on) => Ok(AnswerOrWait::Waits(on)),
            Escape::Wrong(wrong) => Err(Unwritten::Wrong(wrong)),
            Escape::OutOfScope => Err(Unwritten::OutOfScope),
            Escape::Occurs => Err(Unwritten::Occurs),
            Escape::OtherType => Err(Unwritten::OtherType),
        }
    }

    fn passing_wait_up(self) -> Result<Result<Infallible, Unwritten>, Self> {
        passed_up(self)
    }

    fn none_where_made_since(self, made: usize) -> Result<Option<Infallible>, Self> {
        none_since(self, made)
    }
}

/// The wait of an error alone passed up, or the rest of it.
fn passed_up<E: Waited<Answer = Infallible, Error = E> + Copy>(
    error: E,
) -> Result<Result<Infallible, E::Otherwise>, E> {
    match error.keeping() {
        Err(otherwise) => Ok(Err(otherwise)),
        Ok(AnswerOrWait::Waits(_)) => Err(error),
    }
}

/// None where an error alone waits on an unknown made since `made`.
fn none_since<E: Waited<Answer = Infallible, Error = E> + Copy>(
    error: E,
    made: usize,
) -> Result<Option<Infallible>, E> {
    match error.keeping() {
        Ok(AnswerOrWait::Waits(on)) if on.index() >= made => Ok(None),
        Ok(AnswerOrWait::Waits(_)) | Err(_) => Err(error),
    }
}

impl<T, E> Waited for Result<T, E>
where
    E: Waited<Answer = Infallible, Error = E>,
{
    type Answer = T;
    type Otherwise = E::Otherwise;
    type Error = E;

    fn keeping(self) -> Result<AnswerOrWait<T>, E::Otherwise> {
        match self {
            Ok(answer) => Ok(AnswerOrWait::Answer(answer)),
            Err(error) => match error.keeping()? {
                AnswerOrWait::Waits(on) => Ok(AnswerOrWait::Waits(on)),
            },
        }
    }

    fn passing_wait_up(self) -> Result<Result<T, E::Otherwise>, E> {
        match self {
            Ok(answer) => Ok(Ok(answer)),
            Err(error) => match error.passing_wait_up()? {
                Err(otherwise) => Ok(Err(otherwise)),
            },
        }
    }

    fn none_where_made_since(self, made: usize) -> Result<Option<T>, E> {
        match self {
            Ok(answer) => Ok(Some(answer)),
            Err(error) => match error.none_where_made_since(made)? {
                None => Ok(None),
            },
        }
    }
}
