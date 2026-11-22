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
//! **The words of a fault**, written once the rules ended, run a
//! waiting computation with no rule to drive it (`for_words`): where it
//! would wait for an answer, the run is dropped, and the words say
//! nothing of what it would have given.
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
    Begun, Driven, HoldsNoRegion, Reason, Refusal, Root, Value as _, ValueId, ask, drive,
    final_value, handed, rule, take_up, waits,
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
    /// Computations that waited for an answer at least once.
    pub(crate) stopped: Tally,
    /// Waits of runs in place (`driven`), and the trials of test builds:
    /// each pause taken up twice from copies, which end alike.
    pub(crate) waited_in_place: Tally,
    pub(crate) trials: Tally,
    pub(crate) trial_instructions: Tally,
}

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
    /// What a hole stands for, once it is told (`holes.rs`).
    Hole(luminus_rules::Cell),
    /// The hole a hole is pruned to (`rename.rs`).
    Prune(crate::rename::Prune),
    /// A fact of a member of the block in work (`member_facts.rs`).
    Member(crate::member_facts::MemberFact),
}

/// The answers a kept value read, in the order it read them, each once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Handle<Box<[Wanted]>>>);

/// What a rule's computations spend and read: the waiting calls they may
/// begin before it refuses, which the run counts (`luminus_rules::drive`),
/// and the replies the rule received.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    steps: u64,
    replies: Dictionary<Wanted, ValueId>,
}

/// The waiting calls a rule's computations may begin: a bound, past which
/// it refuses.
const STEPS: u64 = 1 << 23;

impl Budget {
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
/// the rule's replies, where a refusal of a property is placed, the
/// question the run waits for, and where its reads start in `READS`.
/// It is saved with the run where it waits.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Computing {
    replies: Dictionary<Wanted, ValueId>,
    /// The question of the rule that drives the run, where one does.
    at: Option<Asked>,
    waits_on: Option<Wanted>,
    reads: usize,
}

std::thread_local! {
    /// The answers the runs of computations on this thread read, in
    /// order, each run's from where its state says (`Computing::reads`):
    /// what a value kept for every rule records it read. A run owns their
    /// top while it works, and leaves them as it found them; a rule that
    /// drives one keeps them where it waits (`waited`).
    static READS: RefCell<Vec<Wanted>> = const { RefCell::new(Vec::new()) };
}

std::thread_local! {
    /// The most waiting calls the computations of one rule began on this
    /// thread since the measure last read it: no rule reads it.
    static MOST_SPENT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The most waiting calls the computations of one rule began since the
/// last call, for the measure (`measure.rs`).
pub(crate) fn most_fuel_spent() -> u64 {
    MOST_SPENT.with(|most| most.replace(0))
}

fn reads_now() -> usize {
    READS.with(|reads| reads.borrow().len())
}

/// `result`, its fault given to the caller to read, and what keeps a
/// computation from ending passed on: the budget spent, or an answer
/// refused. A caller that reads a fault as "no" reads it through this.
pub(crate) fn caught<T>(result: Result<T, Wrong>) -> Result<Result<T, Wrong>, Wrong> {
    match result {
        Err(halt @ (Wrong::Bound | Wrong::Refused(_))) => Err(halt),
        result => Ok(result),
    }
}

impl Reader<'_, '_> {
    /// Where the answers the run reads from here on start, counted from
    /// its own first.
    pub(crate) fn read_mark(self) -> usize {
        reads_now()
            - self
                .region
                .state(|computing: &mut Computing| computing.reads)
    }

    /// The answers the run read since `mark`, each once, in the order
    /// read.
    pub(crate) fn read_since(self, mark: usize) -> Reads {
        let floor = self
            .region
            .state(|computing: &mut Computing| computing.reads);
        READS.with(|reads| first_reads(&self.world.store, &reads.borrow()[floor + mark..]))
    }

    /// The answer of `wanted` where the rule has received it, read as
    /// `reply` reads it; none where it has not.
    pub(crate) fn held(self, wanted: Wanted) -> Option<ValueId> {
        let world = self.world;
        let held = self
            .region
            .state(|computing: &mut Computing| computing.replies.get(&wanted, &world.kept))?;
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Some(held)
    }

    /// The answer of `wanted`, in a run: as the rule received it, or, where
    /// it holds no reply to it, asked, and waited for in place. A refusal
    /// of it is the rule's (`Wrong::Refused`).
    #[waits]
    pub(crate) fn reply(self, wanted: Wanted) -> Result<ValueId, Wrong> {
        self.world.reply(self.region, wanted).await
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

impl World<'_> {
    /// The answer of `wanted`, in the run of `region`, as `Reader::reply`
    /// reads it.
    #[waits]
    pub(crate) fn reply<'w>(
        &'w self,
        region: luminus_rules::Region<'w>,
        wanted: Wanted,
    ) -> Result<ValueId, Wrong> {
        let world = self;
        let (held, at) = region.state(|computing: &mut Computing| {
            (computing.replies.get(&wanted, &world.kept), computing.at)
        });
        let answer = match held {
            Some(answer) => answer,
            None => {
                region.state(|computing: &mut Computing| computing.waits_on = Some(wanted));
                let answer = answer_of(at, wanted, world).await.map_err(Wrong::Refused)?;
                region.state(|computing: &mut Computing| {
                    computing.waits_on = None;
                    computing.replies = computing.replies.insert(wanted, answer, world);
                });
                answer
            }
        };
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Ok(answer)
    }
}

/// The weak head of a value where `read` reads it, as a step of the rule
/// (`waited`).
#[rule]
pub(crate) fn head_answered<'w, 'b>(
    at: Option<Asked>,
    budget: Budget,
    read: ReadUnder<Value>,
    world: &'w World<'b>,
) -> Result<(Budget, Result<Value, Wrong>), Refusal> {
    let value = read.subject;
    waited(
        at,
        budget,
        move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(Reader::of(world, read).in_run(region).weak_head(value))
        },
        world,
    )
    .await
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
pub(crate) fn waited<'w, 'b, T, Begin>(
    at: Option<Asked>,
    budget: Budget,
    begin: Begin,
    world: &'w World<'b>,
) -> Result<(Budget, Result<T, Wrong>), Refusal>
where
    Begin: for<'run> Fn(Root<'run, 'w>) -> Begun<Result<T, Wrong>> + Copy + HoldsNoRegion + 'w,
    T: std::fmt::Debug,
{
    let (budget, result) = driven(at, budget, begin, world).await?;
    match result {
        Err(Wrong::Refused(refusal)) => Err(refusal),
        result => Ok((budget, result)),
    }
}

/// What the run of `begin` gives, whatever it gives, as `waited` drives
/// it: the one driver of the runs of computations. `begin` builds the
/// run's reader from the run's root (`Reader::of`), so what the run
/// freezes is its own. A run that begins more waiting calls than the
/// budget leaves gives `Wrong::Bound`.
#[rule]
pub(crate) fn driven<'w, 'b, O, Begin>(
    at: Option<Asked>,
    budget: Budget,
    begin: Begin,
    world: &'w World<'b>,
) -> Result<(Budget, O), Refusal>
where
    Begin: for<'run> Fn(Root<'run, 'w>) -> Begun<O> + Copy + HoldsNoRegion + 'w,
    O: Outcome + std::fmt::Debug,
{
    world.computed.computations.add(1);
    let floor = reads_now();
    let carried = Computing {
        replies: budget.replies,
        at,
        waits_on: None,
        reads: floor,
    };
    // Only the paused run and the verb it waits on are kept across a
    // wait: what it gives is read where it ends.
    let (mut verb, mut paused) = match drive(&world.kept, carried, budget.steps, begin) {
        Driven::Waits(verb, paused) => (verb, paused),
        ending => return Ok(ended(floor, ending, (world, at))),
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
                    // The fuel left is not compared: a copy taken up
                    // second finds in the memos what the first kept, and
                    // spends less.
                    Driven::Done(result, _, _) => format!("{result:?}"),
                    Driven::Waits(verb, _) => format!("waits {verb:?}"),
                    Driven::Spent(_) => "spent".to_owned(),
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
            Driven::Waits(next, again) => (verb, paused) = (next, again),
            ending => return Ok(ended(floor, ending, (world, at))),
        }
    }
}

/// What a computation gives: a fault, or a refusal of the rule that ran
/// it, where its run began a waiting call past the budget.
pub(crate) trait Outcome {
    fn bound(world: &World<'_>, at: Option<Asked>) -> Self;
}

impl<T> Outcome for Result<T, Wrong> {
    fn bound(_: &World<'_>, _: Option<Asked>) -> Self {
        Err(Wrong::Bound)
    }
}

impl<T> Outcome for Result<T, Refusal> {
    fn bound(world: &World<'_>, at: Option<Asked>) -> Self {
        Err(match at {
            Some(at) => world.fault(at, Wrong::Bound),
            None => world.block_fault(None, Wrong::Bound),
        })
    }
}

/// A fault at a term of the block, as the positivity of a type reads
/// one: where the budget is spent, at the term of the question.
impl<T> Outcome for Result<T, (luminus_terms::Term, Wrong)> {
    fn bound(_: &World<'_>, at: Option<Asked>) -> Self {
        Err((
            at.expect("a computation that faults at a term has a question")
                .term,
            Wrong::Bound,
        ))
    }
}

/// What a run that ended or was spent gives, with the budget it left,
/// its reads dropped.
fn ended<O: Outcome>(
    floor: usize,
    ending: Driven<'_, O, Computing>,
    (world, at): (&World<'_>, Option<Asked>),
) -> (Budget, O) {
    READS.with(|reads| reads.borrow_mut().truncate(floor));
    match ending {
        Driven::Done(result, left, steps) => {
            MOST_SPENT.with(|most| most.set(most.get().max(STEPS - steps)));
            (
                Budget {
                    steps,
                    replies: left.replies,
                },
                result,
            )
        }
        Driven::Spent(left) => (
            Budget {
                steps: 0,
                replies: left.replies,
            },
            O::bound(world, at),
        ),
        Driven::Waits(..) => unreachable!("a run that waits has not ended"),
    }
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
        // What a hole was told, at the end of its bindings
        // (`holes.rs`, `Solution`).
        Wanted::Hole(cell) => {
            final_value::<crate::holes::Solved>(luminus_rules::FactRef::Made(cell))
                .await
                .id()
        }
        Wanted::Prune(prune) => ask(prune).await?.id(),
        Wanted::Member(fact) => final_value::<crate::member_facts::Told>(world.member_fact(fact))
            .await
            .id(),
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

/// What `call` gives, a computation whose result no rule reads: the
/// words of a fault, written once the rules ended. No rule drives it, so
/// it has no reply and none to ask: none where it would wait for an
/// answer, as where it faults.
pub(crate) fn for_words<'w, T, Begin>(begin: Begin) -> Option<T>
where
    Begin: for<'run> FnOnce(Root<'run, 'w>) -> Begun<Result<T, Wrong>> + HoldsNoRegion + 'w,
{
    let kept = Kept::new();
    let floor = reads_now();
    let budget = Budget::new();
    let carried = Computing {
        replies: budget.replies,
        at: None,
        waits_on: None,
        reads: floor,
    };
    let gave = match drive(&kept, carried, budget.steps, begin) {
        Driven::Done(result, _, _) => result.ok(),
        Driven::Waits(..) | Driven::Spent(_) => None,
    };
    READS.with(|reads| reads.borrow_mut().truncate(floor));
    gave
}
