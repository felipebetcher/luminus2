//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`) and a property of a type
//! (`features/properties`). Each is a question of the engine, which a rule
//! answers by asking what it needs.
//!
//! A computation reads an answer in one of two ways, by how it is
//! written.
//!
//! **A waiting computation** (`#[waits]`: evaluation, conversion,
//! unification, the reading of a decided hole and what they call) runs
//! on the frame stack of a run (`luminus_rules::runs`). It reads an
//! answer as a reply its rule received, or, where the rule holds none,
//! asks the question and waits in place for the answer
//! (`Reader::reply`). The run carries the rule's budget and replies
//! (`Computing`, its state). A rule that drives a run (`waited`) hands
//! the engine the verb the run waits on and takes the run up with the
//! reply, its frames kept meanwhile as bytes in the world's `Kept`:
//! nothing in it runs twice. Test builds take each pause up twice more
//! from copies, which must end alike.
//!
//! **A plain computation** runs only where the words of a fault are
//! written, once the rules ended (`for_words`), on a `Work` with no
//! reply. It runs a waiting computation as a run nested on the thread's
//! stacks (`Work::driven`): where that would wait for an answer, the run
//! is dropped and the work stops, giving `Wrong::Stopped`, which unwinds
//! by `?`. A fault caught on the way passes a stop on (`caught`), as it
//! passes on the budget spent and an answer refused. A waiting
//! computation calls no plain code.
//!
//! A computation is a pure function of its arguments and the replies it
//! holds, so what a rule says, and what it asks, follow from its
//! question and the replies it received, and from nothing another rule
//! did.
//!
//! **What is kept for every rule** (`evaluate.rs`, the store's memos) is
//! what a computation that ended gave, with the answers it read
//! (`Reads`; in a run, `READS`). A reader that finds it kept reads those
//! answers again from its own replies: the first it holds no reply to
//! stops it, or makes it wait, as a computing reader would there first.
//!
//! Time: one lookup for each answer read; for each question a run waits
//! on, the copy of its frames out and back. Space: the replies of each rule,
//! the answers each kept value read, and the bytes of each paused run.

use std::cell::RefCell;

use luminus_rules::{
    Driven, HoldsNoValues, Reason, Refusal, Run, Value as _, ValueId, Waitable, ask, drive, handed,
    rule, take_up, waits,
};
use luminus_structures::{Array, Dictionary, Handle, Kept, Tally};

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::OfType;
use crate::layout::{LaidOut, Laying};
use crate::values::{ReadUnder, Value};
use crate::world::{Asked, Wrong};

/// What the computations of a block did, counted for the measure
/// (`measure.rs`): no rule reads it.
#[derive(Default)]
pub(crate) struct Computed {
    /// Computations run (`driven`).
    pub(crate) computations: Tally,
    /// Computations that stopped at a question at least once.
    pub(crate) stopped: Tally,
    /// Steps of a rule taken again from their start.
    pub(crate) taken_again: Tally,
    /// Steps of computation run again: those a run that takes up a
    /// stop runs before it is back where it stopped.
    pub(crate) steps_again: Tally,
    /// Waits of runs in place (`waited`), and the trials of test builds:
    /// each pause taken up twice from copies, which end alike.
    pub(crate) waited_in_place: Tally,
    pub(crate) trials: Tally,
    pub(crate) trial_instructions: Tally,
    /// Waiting computations run from plain code (`Work::driven`).
    pub(crate) nested_runs: Tally,
}

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
}

/// The answers a kept value read, in the order it read them, each once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Handle<Box<[Wanted]>>>);

/// What a rule's computations spend and read: the steps they may take
/// before it refuses, and the replies the rule received.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    steps: u64,
    replies: Dictionary<Wanted, ValueId>,
}

/// The steps a rule may take: a bound, past which it refuses.
const STEPS: u64 = 1 << 22;

impl Budget {
    /// One step: refused past the bound.
    fn spend(&mut self) -> Result<(), Wrong> {
        match self.steps.checked_sub(1) {
            Some(steps) => {
                self.steps = steps;
                Ok(())
            }
            None => Err(Wrong::Bound),
        }
    }

    pub fn new() -> Budget {
        Budget {
            steps: STEPS,
            replies: Dictionary::new(),
        }
    }
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
}

/// A plain computation's run, where a fault's words are written
/// (`for_words`): the budget it spends, and the question it stopped for.
pub struct Work<'a> {
    budget: &'a mut Budget,
    kept: &'a Kept,
    /// The question the run stopped for: once it stopped, it reads no
    /// answer.
    stopped: Option<Wanted>,
}

impl Work<'_> {
    /// `call`, a waiting computation, run from plain code on the budget
    /// of this work, as a run nested on top of the thread's stacks. Where
    /// it would wait for an answer, the run is dropped and the work stops
    /// for that answer.
    pub(crate) fn driven<'run, T, W>(&mut self, call: W) -> Result<T, Wrong>
    where
        W: Waitable<'run, Output = Result<T, Wrong>> + HoldsNoValues,
    {
        if self.stopped.is_some() {
            return Err(Wrong::Stopped);
        }
        let floor = reads_now();
        let carried = Computing {
            budget: *self.budget,
            at: None,
            waits_on: None,
            reads: floor,
            again: None,
            steps_again: 0,
        };
        let (result, left) = match drive(self.kept, carried, call) {
            Driven::Done(result, left) => (result, left),
            Driven::Waits(_, paused) => {
                let left = paused.state();
                debug_assert!(
                    left.waits_on.is_some(),
                    "a run that waits names its question"
                );
                self.stopped = left.waits_on;
                (Err(Wrong::Stopped), left)
            }
        };
        self.budget.steps = left.budget.steps;
        READS.with(|reads| reads.borrow_mut().truncate(floor));
        result
    }
}

/// A waiting computation, as plain code runs it (`Work::driven`).
pub(crate) trait RunFromPlain<'run, T>:
    Waitable<'run, Output = Result<T, Wrong>> + HoldsNoValues
{
    /// The computation run on `work`, as a run nested on top of the
    /// thread's stacks.
    fn driven(self, work: &mut Work<'_>) -> Result<T, Wrong> {
        work.driven(self)
    }
}

impl<'run, T, W: Waitable<'run, Output = Result<T, Wrong>> + HoldsNoValues> RunFromPlain<'run, T>
    for W
{
}

/// `reads`, each once, in the order first read.
fn first_reads(store: &crate::values::Store, reads: &[Wanted]) -> Reads {
    let mut first: Vec<Wanted> = Vec::new();
    for wanted in reads {
        if !first.contains(wanted) {
            first.push(*wanted);
        }
    }
    store.reads(first)
}

/// What a run of a computation carries (`luminus_rules::Run::state`):
/// the rule's budget and replies, where a refusal of a property is placed,
/// the question the run waits for, and where its reads start in `READS`.
/// It is saved with the run where it waits.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Computing {
    budget: Budget,
    /// The question of the rule that drives the run; none in a run nested
    /// in plain code, which never takes up (`Work::driven`).
    at: Option<Asked>,
    waits_on: Option<Wanted>,
    reads: usize,
    /// For the measure: where the run is short of where it stopped, and
    /// the steps it runs again.
    again: Option<Wanted>,
    steps_again: u64,
}

std::thread_local! {
    /// The answers the runs of computations on this thread read, in
    /// order, each run's from where its state says (`Computing::reads`):
    /// what a value kept for every rule records it read. A run owns their
    /// top while it works, and leaves them as it found them; a rule that
    /// drives one keeps them where it waits (`waited`).
    static READS: RefCell<Vec<Wanted>> = const { RefCell::new(Vec::new()) };
}

fn reads_now() -> usize {
    READS.with(|reads| reads.borrow().len())
}

/// One step of the computation `run` runs: refused past the budget.
pub(crate) fn step(run: Run<'_, '_>) -> Result<(), Wrong> {
    run.state(|computing: &mut Computing| {
        if computing.again.is_some() {
            computing.steps_again += 1;
        }
        computing.budget.spend()
    })
}

/// Where the answers `run` reads from here on start, counted from its
/// own first.
pub(crate) fn read_mark(run: Run<'_, '_>) -> usize {
    reads_now() - run.state(|computing: &mut Computing| computing.reads)
}

/// The answers `run` read since `mark`, each once, in the order read.
pub(crate) fn read_since(run: Run<'_, '_>, store: &crate::values::Store, mark: usize) -> Reads {
    let floor = run.state(|computing: &mut Computing| computing.reads);
    READS.with(|reads| first_reads(store, &reads.borrow()[floor + mark..]))
}

/// `result`, its fault given to the caller to read, and what keeps a
/// computation from ending passed on: the budget spent, or a stop for an
/// answer. A caller that reads a fault as "no" reads it through this.
pub(crate) fn caught<T>(result: Result<T, Wrong>) -> Result<Result<T, Wrong>, Wrong> {
    match result {
        Err(halt @ (Wrong::Bound | Wrong::Stopped | Wrong::Refused(_))) => Err(halt),
        result => Ok(result),
    }
}

impl Reader<'_, '_> {
    /// The answer of `wanted`, in a run: as the rule received it, or, where
    /// it holds no reply to it, asked, and waited for in place. A refusal
    /// of it is the rule's (`Wrong::Refused`).
    #[waits]
    pub(crate) fn reply(self, wanted: Wanted) -> Result<ValueId, Wrong> {
        let world = self.world;
        let (held, at) = run.state(|computing: &mut Computing| {
            (
                computing.budget.replies.get(&wanted, &world.kept),
                computing.at,
            )
        });
        let answer = match held {
            Some(answer) => answer,
            None => {
                run.state(|computing: &mut Computing| computing.waits_on = Some(wanted));
                let answer = answer_of(at, wanted, world).await.map_err(Wrong::Refused)?;
                run.state(|computing: &mut Computing| {
                    computing.waits_on = None;
                    computing.budget.replies =
                        computing.budget.replies.insert(wanted, answer, world);
                });
                answer
            }
        };
        run.state(|computing: &mut Computing| {
            if computing.again == Some(wanted) {
                computing.again = None;
            }
        });
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Ok(answer)
    }

    /// Reads again, in a run, the answers a kept value read, each as
    /// `reply` reads it.
    #[waits]
    pub(crate) fn reread(self, reads: Reads) -> Result<(), Wrong> {
        let read = self.world.store.reads_of(reads);
        for index in 0..read.len() {
            self.reply(read[index]).await?;
        }
        Ok(())
    }
}

/// The weak head of a value where `read` reads it, as a step of the rule
/// (`waited`).
#[rule]
pub(crate) fn head_answered<'b>(
    at: Option<Asked>,
    budget: Budget,
    read: ReadUnder<Value>,
    world: &World<'b>,
) -> Result<(Budget, Result<Value, Wrong>), Refusal> {
    let reader = Reader::of(world, read);
    let value = read.subject;
    waited(at, budget, move || reader.weak_head(value), world).await
}

/// What the run of `begin`, a waiting computation of a rule, gives, on
/// the rule's budget and replies: where it waits for an answer, the rule
/// hands the engine the verb it waits on, and takes the run up where it
/// stood with the reply, its frames kept meanwhile as bytes in the
/// world's `Kept`. So nothing it gives was decided while a question was
/// not answered, and nothing in it runs twice. A refusal of a property
/// that names no term is placed at `at`, where there is one.
///
/// Test builds take each pause up twice more from copies, to their end
/// or their next wait, and the two must end alike: a computation is a
/// pure function of its arguments and the replies it holds.
#[rule]
pub(crate) fn waited<'b, 'run, T, Begin, W>(
    at: Option<Asked>,
    budget: Budget,
    begin: Begin,
    world: &World<'b>,
) -> Result<(Budget, Result<T, Wrong>), Refusal>
where
    Begin: Fn() -> W + Copy,
    W: Waitable<'run, Output = Result<T, Wrong>> + HoldsNoValues,
    T: std::fmt::Debug,
{
    let (budget, result) = driven(at, budget, begin, world).await?;
    debug_assert!(
        !matches!(result, Err(Wrong::Stopped)),
        "a run that waits in place does not stop"
    );
    match result {
        Err(Wrong::Refused(refusal)) => Err(refusal),
        result => Ok((budget, result)),
    }
}

/// What the run of `begin` gives, whatever it gives, as `waited` drives
/// it: the one driver of the runs of computations.
#[rule]
pub(crate) fn driven<'b, 'run, O, Begin, W>(
    at: Option<Asked>,
    budget: Budget,
    begin: Begin,
    world: &World<'b>,
) -> Result<(Budget, O), Refusal>
where
    Begin: Fn() -> W + Copy,
    W: Waitable<'run, Output = O> + HoldsNoValues,
    O: std::fmt::Debug,
{
    world.computed.computations.add(1);
    let floor = reads_now();
    let carried = Computing {
        budget,
        at,
        waits_on: None,
        reads: floor,
        again: None,
        steps_again: 0,
    };
    // Only the paused run and the verb it waits on are kept across a
    // wait: what it gives is read where it ends.
    let (mut verb, mut paused) = match drive(&world.kept, carried, begin()) {
        Driven::Done(result, left) => return Ok(ended(world, floor, result, left)),
        Driven::Waits(verb, paused) => (verb, paused),
    };
    world.computed.stopped.add(1);
    loop {
        world.computed.waited_in_place.add(1);
        let reads = READS.with(|reads| {
            let mut reads = reads.borrow_mut();
            let saved = Array::of(reads[floor..].iter().copied(), world);
            reads.truncate(floor);
            saved
        });
        let reply = handed(verb).await;
        let restored = || {
            READS.with(|kept| {
                let mut kept = kept.borrow_mut();
                let floor = kept.len();
                kept.extend_from_slice(reads.read(world));
                floor
            })
        };
        if cfg!(debug_assertions) {
            let counted = luminus_structures::thread_counts();
            let ended = || {
                let mut copy = paused;
                copy.state_mut().reads = restored();
                let ending = match take_up(&world.kept, copy, reply) {
                    Driven::Done(result, _) => format!("{result:?}"),
                    Driven::Waits(verb, _) => format!("waits {verb:?}"),
                };
                READS.with(|kept| kept.borrow_mut().truncate(copy.state().reads));
                ending
            };
            let (first, second) = (ended(), ended());
            assert_eq!(first, second, "two copies of a pause end alike");
            world.computed.trials.add(1);
            world
                .computed
                .trial_instructions
                .add(luminus_structures::thread_counts().0 - counted.0);
        }
        paused.state_mut().reads = restored();
        match take_up(&world.kept, paused, reply) {
            Driven::Done(result, left) => return Ok(ended(world, floor, result, left)),
            Driven::Waits(next, again) => (verb, paused) = (next, again),
        }
    }
}

/// What a run that ended gives, with the budget it left, its reads
/// dropped and what it did counted.
fn ended<O>(world: &World<'_>, floor: usize, result: O, left: Computing) -> (Budget, O) {
    READS.with(|reads| reads.borrow_mut().truncate(floor));
    world.computed.steps_again.add(left.steps_again);
    (left.budget, result)
}

/// The answer of `wanted`, asked; a refusal of a property that names no
/// term is placed at `at`, where there is one.
#[rule]
pub(crate) fn answer_of<'b>(
    at: Option<Asked>,
    wanted: Wanted,
    world: &World<'b>,
) -> Result<ValueId, Refusal> {
    Ok(match wanted {
        // A type met again inside its own layout holds itself by
        // value: it has no size.
        Wanted::Layout(layout) => match ask(layout).await {
            Ok(laid) => laid.id(),
            Err(Refusal::Reason(Reason::AsksItself)) => LaidOut::STUCK.id(),
            Err(refusal) => return Err(refusal),
        },
        Wanted::Property(property) => {
            let answer = ask(property).await;
            answer
                .map_err(|refusal| match at {
                    Some(at) => world.placed(at, refusal),
                    None => refusal,
                })?
                .id()
        }
    })
}

/// What `read` gives, a computation whose result no rule reads: the
/// words of a fault, written once the rules ended. It runs on a `Work`
/// with no reply and no rule to ask, so it stops at the first answer it
/// reads, and gives the stop.
pub(crate) fn for_words<T>(
    read: impl FnOnce(&mut Work<'_>) -> Result<T, Wrong>,
) -> Result<T, Wrong> {
    let (mut budget, kept) = (Budget::new(), Kept::new());
    let mut work = Work {
        budget: &mut budget,
        kept: &kept,
        stopped: None,
    };
    let gave = read(&mut work);
    match work.stopped {
        Some(_) => Err(Wrong::Stopped),
        None => gave,
    }
}
