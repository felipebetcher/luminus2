//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`) and a property of a type
//! (`features/properties`). Each is a question of the engine, which a rule
//! answers by asking what it needs; a computation is a plain function and
//! asks nothing, so it reads what was answered.
//!
//! **Answered.** A rule that asks such a question for a computation keeps
//! its answer here, the one every asker is given (`World::keep_answer`).
//! A computation reads it (`Reader::answered`).
//!
//! **Not answered yet.** A step of evaluation that reads a question with
//! no answer stops there: its value waits on the question
//! (`Head::Unanswered`, `evaluate.rs`), and the question is noted in the
//! computation's work (`Work::want`). Whoever ran it and is a rule asks
//! what it waits on and goes on from where it stopped: a head is read on
//! from the value that waits (`head_answered`), and a step that decides
//! by what it read is taken again (`settled`), reading what evaluation
//! kept. A comparison that fails so is
//! asked again once its questions are answered (`features/levels.rs`,
//! `Holds`); a rule that does not ask them refuses
//! (`Missing::Asked`). So no answer depends on whether a question was asked
//! before: a computation that finishes read only answers.
//!
//! Time: one lookup for each read. Space: one entry for each question
//! answered for a computation.

use luminus_rules::{Reason, Refusal, ask, rule};
use luminus_structures::Filled;

use crate::World;
use crate::evaluate::{Budget, Reader, Work};
use crate::features::properties::OfType;
use crate::layout::Laying;
use crate::values::{ReadUnder, Value};
use crate::world::{Asked, Wrong};

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
}

/// The answers kept, each as its question writes it.
pub(crate) struct Answers {
    answers: Filled<Wanted, u64>,
}

impl Answers {
    pub(crate) fn new() -> Answers {
        Answers {
            answers: Filled::new(),
        }
    }
}

impl World<'_> {
    /// Keeps the answer a rule was given to `wanted`, for the
    /// computations that read it.
    pub(crate) fn keep_answer(&self, wanted: Wanted, answer: u64) {
        self.answers.answers.fill(wanted, answer);
    }
}

impl Reader<'_, '_> {
    /// The answer of `wanted`, where a rule gave it; none, and the
    /// question noted in `work`, where none did yet.
    pub(crate) fn answered(self, work: &mut Work<'_>, wanted: Wanted) -> Option<u64> {
        let answer = self.world.answers.answers.get(&wanted);
        if answer.is_none() {
            work.want(wanted);
        }
        answer
    }
}

/// The answer of `wanted`, asked where no rule gave it yet, and kept for
/// the computations that read it; a refusal of a property that names no
/// term is placed at `at`, where there is one.
#[rule]
pub(crate) fn answer_of<'b>(
    at: Option<Asked>,
    wanted: Wanted,
    world: &World<'b>,
) -> Result<u64, Refusal> {
    if let Some(answer) = world.answers.answers.get(&wanted) {
        return Ok(answer);
    }
    let answer = match wanted {
        // A type met again inside its own layout holds itself by
        // value: it has no size.
        Wanted::Layout(layout) => match ask(layout).await {
            Ok(laid) => luminus_rules::Value::id(laid).0,
            Err(Refusal::Reason(Reason::AsksItself)) => 0,
            Err(refusal) => return Err(refusal),
        },
        Wanted::Property(property) => {
            let answer = ask(property).await;
            answer
                .map_err(|refusal| match at {
                    Some(at) => world.placed(at, refusal),
                    None => refusal,
                })?
                .0
        }
    };
    world.keep_answer(wanted, answer);
    Ok(answer)
}

/// Asks each question of `wanted` and keeps its answer, as `answer_of`.
#[rule]
pub(crate) fn ask_wanted<'b>(
    at: Option<Asked>,
    wanted: Vec<Wanted>,
    world: &World<'b>,
) -> Result<(), Refusal> {
    for wanted in wanted {
        answer_of(at, wanted, world).await?;
    }
    Ok(())
}

/// The weak head of a value where `read` reads it: where the reading
/// stops for an answer not given yet, the answer is asked and the
/// reading goes on from the value it stopped at (`evaluate.rs`).
#[rule]
pub(crate) fn head_answered<'b>(
    at: Option<Asked>,
    read: ReadUnder<Value>,
    world: &World<'b>,
) -> Result<Result<Value, Wrong>, Refusal> {
    let reader = Reader::of(world, read);
    let mut budget = Budget::new();
    let mut value = read.subject;
    loop {
        let (head, wanted) = {
            let mut work = budget.work();
            let head = reader.weak_head(&mut work, value);
            (head, work.wanted().to_vec())
        };
        let questions = match head {
            Ok(head) => match world.store.unanswered(head) {
                Some(question) => {
                    value = head;
                    vec![question]
                }
                None => return Ok(Ok(head)),
            },
            Err(Wrong::Bound) => return Ok(Err(Wrong::Bound)),
            Err(wrong) if wanted.is_empty() => return Ok(Err(wrong)),
            Err(_) => wanted,
        };
        ask_wanted(at, questions, world).await?;
    }
}

/// What `step` gives, a computation that decides by what it reads:
/// where it read an answer not given yet, the answer is asked and the
/// step taken again, which reads on from the values it made, all kept
/// (`evaluate.rs`).
#[rule]
pub(crate) fn settled<'b, T, Step>(
    at: Option<Asked>,
    step: Step,
    world: &World<'b>,
) -> Result<Result<T, Wrong>, Refusal>
where
    Step: FnMut(&mut Work<'_>) -> Result<T, Wrong> + Clone,
    T: Clone,
{
    let mut step = step;
    let mut budget = Budget::new();
    loop {
        let wanted = {
            let mut work = budget.work();
            let result = step(&mut work);
            let wanted = work.wanted().to_vec();
            if wanted.is_empty() || matches!(result, Err(Wrong::Bound)) {
                return Ok(result);
            }
            wanted
        };
        ask_wanted(at, wanted, world).await?;
    }
}
