//! The run of a rule, as the engine drives it: the one driver of the
//! runs of a language's functions (`listing.rs` holds each rule's run
//! as a frame).
//!
//! A listed function is a `#[waits]` function of its question and the
//! world. Its call is begun on a run of its own (`drive`), with the state
//! the world starts a run with and the world's fuel. Where the run waits
//! on a verb, it is paused, its frames and its region moved out with it
//! (`Paused`), and the engine performs the verb; the reply takes it up
//! where it stood. A run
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
//! Time: per step, the run's frames and region moved in and out, O(1);
//! per trial of a test build, a copy of its frames and a run to the next
//! wait.

use std::cell::Cell as Counter;

use luminus_structures::{Kept, Shareable};

use crate::datum::{Answer, Datum, Erased, Place, Refusal, word_of};
use crate::runs::{Begins, Driven, HoldsNoRegion, Paused, Root, drive, take_up};
use crate::verbs::{Owned, Posed, Reply, Verb};

/// What the world of a language gives the runs of its rules: what they
/// keep on purpose, the state each run starts with, its fuel, and what a
/// run past it is refused with. It sees each run at its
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
    /// Where the content of each kind of handle is, for the order by
    /// structure (`luminus_structures::contents!`).
    fn stores(&self) -> &dyn luminus_structures::Stores {
        &luminus_structures::NoStores
    }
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
    /// The error of a block the explanation refused: the least root of
    /// what its run met, by place, then by the order by structure. The
    /// world says it as a refusal of its own; by default, the engine's.
    fn fault(&self, conflict: Conflict<'_>) -> Refusal {
        let _ = conflict;
        Refusal::TakenBack(crate::datum::TakenBack(()))
    }
    /// A place written for a person, as the world reads the source: what
    /// a trace of a run shows of where a run stands. By default its three
    /// numbers.
    fn write_place(&self, place: Place, out: &mut String) {
        let Place {
            statement,
            node,
            within,
        } = place;
        let _ = std::fmt::Write::write_fmt(
            out,
            format_args!("statement {statement} node {node}.{within}"),
        );
    }
    /// A refusal written for a person, its data as the world reads them:
    /// what a trace shows of why a run did not answer. By default, the
    /// kind of refusal alone, since the engine knows no kind of a rule's
    /// data.
    fn write_refusal(&self, refusal: Refusal, out: &mut String) {
        out.push_str(match refusal {
            Refusal::Data(_) => "refused",
            Refusal::TakenBack(_) => "taken back",
        });
    }
}

/// A conflict the explanation found to be a block's error: what met, and
/// the places of the runs it comes from, the least first (`Runs::fault`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Conflict<'a> {
    pub met: Met<'a>,
    pub places: &'a [Place],
}

/// What a conflict met (`Engine.v`, `met`): it names what met, never a
/// value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Met<'a> {
    /// A fact's join refused.
    Clash(Owned),
    /// A class the language's equation refused, or two decisions of one
    /// hole: the hole met there, by what its maker said, where one was,
    /// and the equation's refusal, where it refused.
    Unequal {
        hole: Option<Erased>,
        refused: Option<Refusal>,
    },
    /// A required question answered otherwise: the question, the answer
    /// it was required to have, and what it gave.
    Unmet {
        question: Posed,
        required: Erased,
        given: Result<Erased, Refusal>,
    },
    /// A class that holds a value that reaches it: what the hole's maker
    /// said.
    Cycle(Option<Erased>),
    /// A group refused as stuck, with what its tasks waited on.
    Stuck(&'a [Waited]),
    /// An action whose run found no answer, a choice's or one of the
    /// first stage, and its refusal.
    Unanswered { action: Posed, refused: Refusal },
    /// A block that answered the engine's refusal.
    GivenUp,
}

/// What a stuck task waited on: a block's fact, or a hole, by what its
/// maker said.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Waited {
    Fact(Owned),
    Hole(Erased),
}

/// A world that gives the runs nothing of its own but its `Kept`.
impl Runs for Kept {
    type State = ();
    fn kept(&self) -> &Kept {
        self
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        Refusal::TakenBack(crate::datum::TakenBack(()))
    }
}

/// What a step of a rule's run came to: its answer, or the verb it waits
/// on and the run, paused.
pub(crate) enum Ran<'w, A, S> {
    Answered(Answer),
    Waits(Verb, Paused<'w, Result<A, Refusal>, S>),
}

/// The run of `call`, the call of a listed function, begun.
pub(crate) fn begun<'w, W: Runs, A: Datum, C>(world: &'w W, call: C) -> Ran<'w, A, W::State>
where
    C: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w,
{
    RUNS.with(|runs| runs.begun.set(runs.begun.get() + 1));
    let driven = drive(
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
pub(crate) fn resumed<'w, W: Runs, A: Datum>(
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
            match take_up(copy, reply) {
                Driven::Done(answer, state, _) => {
                    world.ended(state, 0);
                    format!("{:?}", answer.map(word_of))
                }
                Driven::Waits(verb, paused) => {
                    world.ended(paused.state(), 0);
                    format!("waits {verb:?}")
                }
                Driven::Spent(state) => {
                    world.ended(state, 0);
                    "spent".to_owned()
                }
                Driven::Unlent(_) => unlent(),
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
    ran(world, take_up(paused, reply))
}

fn ran<'w, W: Runs, A: Datum>(
    world: &'w W,
    driven: Driven<'w, Result<A, Refusal>, W::State>,
) -> Ran<'w, A, W::State> {
    match driven {
        Driven::Done(answer, state, left) => {
            world.ended(state, W::FUEL - left);
            Ran::Answered(answer.map(word_of))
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
        Driven::Unlent(_) => unlent(),
    }
}

/// A rule's run that read content no reader was lent for: the engine
/// lends its reader to every run it drives (`engine::reading`).
fn unlent() -> ! {
    panic!("the engine lends its reader of content to every run it drives")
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
