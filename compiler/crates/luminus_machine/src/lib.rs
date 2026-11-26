//! The engine: it runs any listing of `luminus_rules`, and knows no
//! feature. It is `scratchpad/proof/Engine.v` in Rust, definition by
//! definition; `scratchpad/kernel-on-machine/engine.md` is its design and
//! `scratchpad/kernel-on-machine/boundary.md` the line between it and the
//! rules.
//!
//! This file is the engine's face: what the crates over the engine call
//! to run a language. The engine reads a language only through
//! `luminus_rules::engine`.

#![feature(coroutine_trait)]

mod checks;
mod classes;
mod engine;
mod explanation;
mod faults;
mod groups;
mod language;
#[cfg(test)]
mod model_states;
mod orders;
mod reading;
mod stability;
mod store;
mod tasks;
mod tell;
mod trace;

use std::any::TypeId;

use luminus_rules::engine::{Answer, Owned, Posed, Rules};
use luminus_rules::{Erased, Question, Refusal, Runs};

use crate::engine::Engine;
pub use crate::orders::Reached;
use crate::reading::Reading;

/// A run of a language over the world `W`.
pub struct Machine<'w, W: Runs + 'w, R: Rules<'w, W>> {
    engine: Engine<'w, W, R>,
    /// What the run did before it was explained, where it was, and the
    /// steps it took.
    ran: Option<(Counts, u64)>,
}

/// How a run ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ending {
    /// No step is left.
    Done,
    /// The limit of steps was reached: nothing is answered for it.
    Stopped,
    /// The run ended, and the explanation of a block it refused reached
    /// the limit: each block's verdict is the run's, and a refused block
    /// has no error (`Machine::errors` is empty). The limit only stopped
    /// the explanation; it refused nothing.
    Unexplained,
    /// The run ended at a fault of the rules (`Machine::fault`).
    Faulted,
}

/// A fault of the rules: it ends the run, in no order a rule can catch.
/// Of several a state holds, the least by structure is named
/// (`Engine.v`, `fault_now`). A hole is named by what its maker said.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fault {
    /// A fact read whole at a barrier moved. A hole read at a barrier
    /// stays what that read saw (`frozen_now`), so only a fact can.
    FedBack(Owned),
    /// A conflict at a hole that two makers side by side each made and
    /// told.
    OneHoleTwoUnknowns(Erased),
    /// A value whose parts do not lie below it by the language's measure.
    Unmeasured(Erased),
    /// Two distinct choices the order by structure finds equal.
    Alike(Posed, Posed),
}

/// What a run did, counted where it is done: what the measures write. No
/// step reads it.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    /// Questions asked whose rule ran.
    pub rules_run: u64,
    /// Questions asked that ran their rule in a round.
    pub rounds: u64,
    /// Rounds started again from what the last one answered.
    pub rounds_again: u64,
    /// Questions asked and answered at once, by a question open above.
    pub answered_at_once: u64,
    /// Two classes met through their canonical members.
    pub meetings: u64,
    /// Runs of the language's equation.
    pub equation_tasks: u64,
    /// Holes made as parts of an imitation.
    pub part_holes: u64,
    /// Decisions taken at a barrier.
    pub barriers: u64,
    /// Trials opened: a choice taken, or a candidate a choice tries.
    pub trials_opened: u64,
    /// Over the trials opened, how many trials each is inside, itself
    /// counted: their sum, and the most.
    pub trial_depths: u64,
    pub deepest_trial: u64,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// Each block's question asked once, in a group of its own, with the
    /// rules run in `world` (`Engine.v`, the start). Any question may be a
    /// block's: its rule runs in the block's group, and the facts named by
    /// the block's datum are the block's.
    pub fn conduct(rules: R, world: &'w W, blocks: &[Posed]) -> Self {
        let mut machine = Machine {
            engine: Engine::start(rules, world, blocks),
            ran: None,
        };
        machine.traced(None);
        machine
    }

    /// The run labelled `label` in its trace: the names the block it
    /// checks writes, by commas, any of which `block=` of `LUMINUS_TRACE`
    /// selects (`trace.rs`). A run no caller labels is traced only where
    /// no block is selected. Called before the run steps; it changes no
    /// answer, and where no trace is chosen `label` is not called.
    pub fn trace_as(&mut self, label: impl FnOnce() -> String) {
        if trace::chosen() {
            self.traced(Some(&label()));
        }
    }

    /// The trace the variable chooses for a run of `label`, where it
    /// chooses one.
    fn traced(&mut self, label: Option<&str>) {
        if let Some(mut old) = self.engine.trace.take() {
            old.forget();
        }
        self.engine.trace = trace::Trace::chosen(label, self.engine.drawn);
        self.engine.trace_stores();
    }

    /// Takes steps until none is left, or `limit` steps were taken. A
    /// limit only refuses: nothing is answered for a run it stops.
    ///
    /// Where the engine refused a block, the run is asked again,
    /// explaining (`engine.md`, section 10): in one order, keeping the
    /// conflicts of each block's own work. Each refused block's roots are
    /// said by the world (`Runs::fault`), and the block is refused with
    /// the least. The verdicts and Root's facts are the run's: a block
    /// refused running is refused explaining.
    pub fn run(&mut self, limit: u64) -> Ending {
        let ending = self.run_traced(limit);
        if self.engine.trace.is_some() {
            let counts = self.counts();
            self.engine.trace_run(&format!(
                "the run ends {ending:?} after {} steps: {counts:?}",
                self.engine.steps
            ));
            self.engine.trace_flush();
        }
        ending
    }

    fn run_traced(&mut self, limit: u64) -> Ending {
        self.engine.trace_run("the run begins");
        let ended = self.steps_until(limit);
        if ended != Ending::Done || self.engine.explaining || !self.engine.any_taken_back() {
            return ended;
        }
        self.ran = Some((self.counts(), self.engine.steps));
        let verdicts: Vec<Option<Answer>> = self
            .engine
            .state
            .blocks
            .iter()
            .map(|block| block.verdict)
            .collect();
        self.engine.explain();
        let explained = self.steps_until(limit);
        if explained == Ending::Stopped {
            for (block, verdict) in self.engine.state.blocks.iter_mut().zip(verdicts) {
                block.verdict = verdict;
                block.errors.clear();
            }
            return Ending::Unexplained;
        }
        if explained != Ending::Done {
            return explained;
        }
        // Explaining is one order of the run, and every order ends alike
        // (`answers_where_the_run_does`, `refused_where_the_run_is`): a
        // block it ends otherwise than the run did is a verdict that reads
        // the order. Free: both verdicts are at hand.
        if cfg!(debug_assertions) {
            for (block, (held, ran)) in self.engine.state.blocks.iter().zip(&verdicts).enumerate() {
                assert_eq!(
                    held.verdict.map(|verdict| verdict.is_ok()),
                    ran.map(|verdict| verdict.is_ok()),
                    "block {block} ends apart running and explaining: its verdict reads the order"
                );
            }
        }
        self.engine.report_roots();
        for (block, verdict) in self.engine.state.blocks.iter_mut().zip(verdicts) {
            block.verdict = match (verdict, block.errors.first()) {
                (Some(Err(_)), Some(error)) => Some(Err(*error)),
                _ => verdict,
            };
        }
        Ending::Done
    }

    /// Steps taken until none is left or the limit; the state it ends in
    /// checked (`checks.rs`).
    fn steps_until(&mut self, limit: u64) -> Ending {
        let mut ending = Ending::Stopped;
        while self.engine.steps < limit {
            if !self.engine.step() {
                ending = match self.engine.state.faulted {
                    Some(_) => Ending::Faulted,
                    None => Ending::Done,
                };
                break;
            }
        }
        self.engine.check();
        ending
    }

    /// The steps taken in an order drawn from `seed`: every order ends
    /// alike, so it changes no answer.
    pub fn draw_order(&mut self, seed: u64) {
        self.engine.drawn = Some(seed);
        if let Some(trace) = &mut self.engine.trace {
            trace.drawn(seed);
        }
    }

    /// The verdict of the block asked as `block`, where it has left. A
    /// block the explanation refused is refused with what the world says
    /// of its error (`Runs::fault`).
    pub fn verdict<Q: Question>(&self, block: Q) -> Option<Result<Q::Answer, Refusal>> {
        let posed = luminus_rules::posed(block);
        let found = self
            .engine
            .state
            .blocks
            .iter()
            .find(|held| held.posed == posed)?;
        let answer = found.verdict?;
        Some(answer.map(|word| {
            Reading::<W, R>::erased(TypeId::of::<Q::Answer>(), word)
                .read::<Q::Answer>()
                .expect("a block's answer of its question's kind")
        }))
    }

    /// What the world said of each root of the block asked as `block`,
    /// where the explanation refused it (`Runs::fault`): one refusal for
    /// each root, the roots by the least place of their sources, then by
    /// the order by structure, so the list is a function of the roots.
    /// Empty for a block that answered, or one its own rule refused.
    pub fn errors<Q: Question>(&self, block: Q) -> Vec<Refusal> {
        let posed = luminus_rules::posed(block);
        self.engine
            .state
            .blocks
            .iter()
            .find(|held| held.posed == posed)
            .map_or_else(Vec::new, |held| held.errors.clone())
    }

    /// The fault of the rules the run ended at.
    pub fn fault(&self) -> Option<Fault> {
        self.engine.state.faulted
    }

    /// Each fact Root holds, with its value, read as what the fact holds.
    pub fn facts(&self) -> Vec<(Owned, Erased)> {
        self.engine
            .state
            .root
            .iter()
            .map(|(fact, value)| (*fact, self.engine.reading.fact_value(*fact, *value)))
            .collect()
    }

    /// What the run did, counted; of a run explained, what it did before.
    pub fn counts(&self) -> Counts {
        if let Some((ran, _)) = self.ran {
            return ran;
        }
        let mut counts = self.engine.counts;
        for block in &self.engine.state.blocks {
            let work = block.store.work;
            counts.meetings += work.meetings;
            counts.equation_tasks += work.equation_tasks;
            counts.part_holes += work.part_holes;
        }
        counts
    }

    /// The steps the run took before it was explained, where it was.
    pub fn steps_before_explaining(&self) -> Option<u64> {
        self.ran.map(|(_, steps)| steps)
    }

    /// The steps taken.
    pub fn steps_taken(&self) -> u64 {
        self.engine.steps
    }

    /// Every order from the state the run is in, as the model's search
    /// takes them, at most `cap` states, alike states one: what the model
    /// counts over them (`RUST.md`, the reference). The run is left as it
    /// was.
    pub fn every_order(&mut self, cap: u64) -> Reached {
        self.engine.every_order(cap)
    }
}
