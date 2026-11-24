//! The run of a rule, as the engine drives it: the one driver of the
//! runs of a language's functions (`listing.rs` holds each rule's run
//! as a frame).
//!
//! A listed function is a `#[waits]` function of its question and the
//! world. Its call is begun on a run of its own (`drive`), with the state
//! the world starts a run with and the world's fuel. Where the run waits
//! on a verb, it is paused, its frames its own bytes (`Paused`), and the
//! engine performs the verb; the reply takes it up where it stood. A run
//! past its fuel is refused, as the world says.
//!
//! The world sees each run of its own at its edges (`Runs`): as it starts,
//! pauses, is taken up and ends, so that what it keeps of a run beside
//! the run's state, as the checker keeps the answers a computation read,
//! follows the run.
//!
//! Test builds take a pause up twice more from copies, to their end or
//! their next wait, and the two must end alike: a run is a function of its
//! call and the replies it is given. A rule's run pauses at every verb, so
//! one pause in `TRIED` on each thread is tried, chosen by a count, the
//! same in every run.
//!
//! Time: per step, a write of the run's frames back on the stacks and out
//! again, O(their bytes); per trial of a test build, a run to the next
//! wait.

use std::cell::Cell as Counter;

use luminus_structures::{Kept, Shareable};

use crate::runs::{Begins, Driven, HoldsNoRegion, Paused, Root, drive, take_up};
use crate::values::{Answer, Reason, Refusal, Value};
use crate::verbs::{Reply, Verb};

/// What the world of a language gives the runs of its rules: where a
/// paused run keeps what it froze, the state each run starts with, its
/// fuel, and what a run past it is refused with. It sees each run at its
/// edges, to keep beside the run what follows it.
pub trait Runs: Shareable {
    /// What a run carries (`Region::state`).
    type State: Copy + 'static;
    /// The fuel of a run: a bound, past which it is refused (`spent`). A
    /// limit only refuses.
    const FUEL: u64 = 1 << 23;
    /// What spends a run's fuel: each waiting call it begins and its work,
    /// or its work alone (`Spends`).
    const SPENDS: crate::runs::Spends = crate::runs::Spends::Calls;
    fn kept(&self) -> &Kept;
    /// The state a run starts with.
    fn starting(&self) -> Self::State;
    /// A run waits: its state, before it is kept.
    fn paused(&self, _state: &mut Self::State) {}
    /// A run is taken up: its state, before it goes on.
    fn taken_up(&self, _state: &mut Self::State) {}
    /// A run ended with this state, having spent `spent` of its fuel;
    /// or a copy of it, taken up to be compared, ended or paused, with
    /// none counted.
    fn ended(&self, _state: Self::State, _spent: u64) {}
    /// What a run that spent past its fuel is refused with.
    fn spent(&self, state: Self::State) -> Refusal;
    /// What an attempt opened in the order of the source is refused with,
    /// where it failed: what it `met`, with the questions and actions that
    /// was met under, innermost first (`under`). Its steps go in one order,
    /// so what it met first is the first in the source, the same in every
    /// order the engine runs in. An attempt in any other order is refused
    /// with `Conflicted`, whichever conflict it met first.
    fn failed(&self, _met: Met<'_>, _under: &[crate::verbs::Asked]) -> Refusal {
        Refusal::Reason(Reason::Conflicted)
    }
}

/// What an attempt opened in the order of the source failed with, as its
/// world reads it (`Runs::failed`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Met<'a> {
    /// A refusal: what its body answered, or what a required question or
    /// a posted action gave.
    Refused(Refusal),
    /// What the language's equation refused two values with, and what the
    /// maker said of the hole they were met at that the language's order
    /// puts first, read while the hole lives; none where nothing said.
    Unequal(Refusal, Option<crate::ValueId>),
    /// A required question that answered otherwise than required.
    Unmet(crate::verbs::Asked),
    /// A group no step could move: what the maker of each hole its tasks
    /// waited on said it is, read while the hole lives, the task at the
    /// earliest place first; none where they waited on no hole. Which one
    /// the refusal names is the language's to say.
    Stuck(&'a [crate::ValueId]),
    /// A hole bound to a value that reaches it, with what its maker said it
    /// is.
    Cycle(Option<crate::ValueId>),
    /// A tell of a fact its join refused.
    Clash,
}

/// A world that gives the runs nothing of its own: its `Kept` is where
/// they keep what they freeze.
impl Runs for Kept {
    type State = ();
    fn kept(&self) -> &Kept {
        self
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        Refusal::Reason(Reason::Spent)
    }
}

/// What a step of a rule's run came to: its answer, or the verb it waits
/// on and the run, paused.
pub(crate) enum Ran<'w, A, S> {
    Answered(Answer),
    Waits(Verb, Paused<'w, Result<A, Refusal>, S>),
}

/// The run of `call`, the call of a listed function, begun.
pub(crate) fn begun<'w, W: Runs, A: Value, C>(world: &'w W, call: C) -> Ran<'w, A, W::State>
where
    C: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w,
{
    RUNS.with(|runs| runs.begun.set(runs.begun.get() + 1));
    let driven = drive(
        world.kept(),
        world.starting(),
        crate::runs::Fuel {
            left: W::FUEL,
            spends: W::SPENDS,
        },
        move |root: Root<'_, 'w>| call.begin(root),
    );
    ran(world, driven)
}

/// `paused` taken up with `reply`.
pub(crate) fn resumed<'w, W: Runs, A: Value>(
    world: &'w W,
    mut paused: Paused<'w, Result<A, Refusal>, W::State>,
    reply: Reply,
) -> Ran<'w, A, W::State> {
    let taken = RUNS.with(|runs| {
        runs.taken_up.set(runs.taken_up.get() + 1);
        runs.ever_taken_up.set(runs.ever_taken_up.get() + 1);
        runs.ever_taken_up.get()
    });
    if cfg!(debug_assertions) && taken.is_multiple_of(TRIED) {
        let counted = luminus_structures::thread_counts();
        let ending = || {
            let mut copy = paused.clone();
            world.taken_up(copy.state_mut());
            match take_up(world.kept(), copy, reply) {
                Driven::Done(answer, state, _) => {
                    world.ended(state, 0);
                    format!("{:?}", answer.map(Value::id))
                }
                Driven::Waits(verb, paused) => {
                    world.ended(paused.state(), 0);
                    format!("waits {verb:?}")
                }
                Driven::Spent(state) => {
                    world.ended(state, 0);
                    "spent".to_owned()
                }
            }
        };
        let (first, second) = (ending(), ending());
        assert_eq!(first, second, "two copies of a pause end alike");
        RUNS.with(|runs| {
            runs.trials.set(runs.trials.get() + 1);
            runs.trial_instructions.set(
                runs.trial_instructions.get() + luminus_structures::thread_counts().0 - counted.0,
            );
        });
    }
    world.taken_up(paused.state_mut());
    ran(world, take_up(world.kept(), paused, reply))
}

fn ran<'w, W: Runs, A: Value>(
    world: &'w W,
    driven: Driven<'w, Result<A, Refusal>, W::State>,
) -> Ran<'w, A, W::State> {
    match driven {
        Driven::Done(answer, state, left) => {
            world.ended(state, W::FUEL - left);
            Ran::Answered(answer.map(Value::id))
        }
        Driven::Waits(verb, mut paused) => {
            RUNS.with(|runs| runs.paused.set(runs.paused.get() + 1));
            world.paused(paused.state_mut());
            Ran::Waits(verb, paused)
        }
        Driven::Spent(state) => {
            world.ended(state, W::FUEL);
            Ran::Answered(Err(world.spent(state)))
        }
    }
}

/// Of the pauses taken up on a thread, test builds try one in this many.
const TRIED: u64 = 64;

/// What the runs of rules on this thread did, counted for a measure: no
/// rule reads it.
#[derive(Clone, Copy, Default, Debug)]
pub struct RunMeasure {
    /// Runs begun.
    pub begun: u64,
    /// Pauses, and runs taken up.
    pub paused: u64,
    pub taken_up: u64,
    /// The pauses of test builds taken up twice more from copies, and the
    /// instructions they took.
    pub trials: u64,
    pub trial_instructions: u64,
}

struct Counts {
    /// The pauses taken up since the thread began, which choose those
    /// tried; no measure resets it.
    ever_taken_up: Counter<u64>,
    begun: Counter<u64>,
    paused: Counter<u64>,
    taken_up: Counter<u64>,
    trials: Counter<u64>,
    trial_instructions: Counter<u64>,
}

std::thread_local! {
    static RUNS: Counts = const {
        Counts {
            ever_taken_up: Counter::new(0),
            begun: Counter::new(0),
            paused: Counter::new(0),
            taken_up: Counter::new(0),
            trials: Counter::new(0),
            trial_instructions: Counter::new(0),
        }
    };
}

/// What the runs of rules on this thread did since the last call.
pub fn run_measure() -> RunMeasure {
    RUNS.with(|runs| RunMeasure {
        begun: runs.begun.replace(0),
        paused: runs.paused.replace(0),
        taken_up: runs.taken_up.replace(0),
        trials: runs.trials.replace(0),
        trial_instructions: runs.trial_instructions.replace(0),
    })
}
