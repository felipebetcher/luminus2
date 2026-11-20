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
//! each question noted, keeps the answers, and runs it again; what
//! evaluation made is kept, and a value that waits is read on from where
//! it stopped. A comparison that fails so is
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
use crate::evaluate::{Reader, Work};
use crate::features::properties::OfType;
use crate::layout::Laying;
use crate::world::Asked;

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

/// Asks each question of `wanted` and keeps its answer; a refusal of a
/// property that names no term is placed at `at`, where there is one.
#[rule]
pub(crate) fn ask_wanted<'b>(
    at: Option<Asked>,
    wanted: Vec<Wanted>,
    world: &World<'b>,
) -> Result<(), Refusal> {
    for wanted in wanted {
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
    }
    Ok(())
}
