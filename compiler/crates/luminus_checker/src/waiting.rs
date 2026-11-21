//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`) and a property of a type
//! (`features/properties`). Each is a question of the engine, which a rule
//! answers by asking what it needs. A computation is a plain function and
//! asks nothing: it reads an answer only as a reply its rule received.
//!
//! **A computation runs inside a step of its rule** (`settled`), and
//! nowhere else: only this module makes a `Work`, so a rule cannot run a
//! computation and drop what it read. The work holds the rule's budget
//! and the replies it received (`Budget`), one value the rule hands from
//! step to step.
//!
//! **A computation stops at the first answer it reads that its rule holds
//! no reply to** (`Reader::answered`): the read gives `Wrong::Stopped`,
//! which unwinds by `?`. A fault caught on the way passes a stop on
//! (`caught`), as it passes on the budget spent. Each resume point the
//! stop crosses notes a frame (`Work::stopped_at`): what its level needs
//! to go on, `Copy`, holding handles only. The rule asks the question,
//! adds its reply, and takes the frames up, innermost first, in one loop
//! (`settled`): a frame gives what its level gives, handed to the call it
//! stopped in (`Work::given`), and a frame that stops again puts its new
//! frames in front of those left. A level that is no resume point is
//! taken again from the nearest resume point around it, and the step
//! itself from its start, with what the outermost frame gave handed to
//! the call that frame is of.
//!
//! The frames of a stop are frozen in one array of `Kept`, which has no
//! equality: a frame can be no question, no answer and no key. What a
//! frame gives is what its level gives taken again from its start with
//! the same replies, since a computation is a pure function of its
//! replies; test builds take every computation that stopped again from
//! its start and compare the two (`settled`). So what a rule says, and
//! what it asks, follow from its question and the replies it received,
//! and from nothing another rule did.
//!
//! **What is kept for every rule** (`evaluate.rs`, the store's memos) is
//! what a computation that ended gave, with the answers it read
//! (`Reads`). A reader that finds it kept reads those answers again from
//! its own replies: the first it holds no reply to stops it, as a
//! computing reader would stop there first.
//!
//! Time: one lookup for each answer read; for each question a rule asks
//! for its computations, the frames of the stop taken up, each from where
//! its level stopped, and the levels between resume points taken again.
//! Space: the replies of each rule, the answers each kept value read, and
//! the frames of each stop.

use luminus_rules::{Reason, Refusal, Value as _, ValueId, ask, rule};
use luminus_structures::{Array, Dictionary, GrowingStack, Handle, Kept, Stacks, Tally, deeper};

use crate::World;
use crate::convert::{ComparisonCall, ComparisonFrame, Need};
use crate::evaluate::Reader;
use crate::features::properties::OfType;
use crate::layout::{LaidOut, Laying};
use crate::values::{ReadUnder, Value};
use crate::world::{Asked, Wrong};

/// What the computations of a block did, counted for the measure
/// (`measure.rs`): no rule reads it.
#[derive(Default)]
pub(crate) struct Computed {
    /// Computations run (`settled`).
    pub(crate) computations: Tally,
    /// Computations that stopped at a question at least once.
    pub(crate) stopped: Tally,
    /// Steps of a rule taken again from their start.
    pub(crate) taken_again: Tally,
    /// Steps of computation run again: those a run that takes up a
    /// stop runs before it is back where it stopped.
    pub(crate) steps_again: Tally,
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

/// A resume point a stop crossed: what its level needs to go on.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Frame {
    Comparison(ComparisonFrame),
}

impl Frame {
    /// The level taken up where it stopped, as far as the replies go.
    fn resume(self, world: &World<'_>, work: &mut Work<'_>) -> Result<Given, Wrong> {
        match self {
            Frame::Comparison(frame) => frame.resume(world, work),
        }
    }

    /// The call whose level this frame takes up.
    fn call(self) -> Call {
        match self {
            Frame::Comparison(frame) => Call::Comparison(frame.call()),
        }
    }
}

/// The call of a resume point: what a frame taken up gives is handed to
/// the run that makes this call again.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Call {
    Comparison(ComparisonCall),
}

/// What the call of a resume point gives.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Given {
    /// Whether two values compare, and the needs the comparison added.
    Same { same: bool, needs: Array<Need> },
}

/// Where a run that takes up a stop is still short of where it stopped:
/// until it reads the answer it stopped for, or is handed what a frame
/// gave. Its steps are counted as run again.
#[derive(Clone, Copy, Debug)]
enum Again {
    Read(Wanted),
    Handed,
}

/// What a rule's computations spend and read: the steps they may take
/// before it refuses, and the replies the rule received.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    steps: u64,
    replies: Dictionary<Wanted, ValueId>,
}

/// The steps a rule may take: a bound, past which it refuses.
const STEPS: u64 = 1 << 22;

/// The bytes the stacks of one computation may grow to: a bound, past
/// which it refuses.
const STACK: usize = 1 << 30;

impl Budget {
    pub fn new() -> Budget {
        Budget {
            steps: STEPS,
            replies: Dictionary::new(),
        }
    }

    /// A run that spends this budget, on a stack that grows, reading the
    /// replies in `kept`, handed `handed` for the call a frame it takes
    /// up stopped in.
    fn work<'a>(
        &'a mut self,
        kept: &'a Kept,
        handed: Option<(Call, Result<Given, Wrong>)>,
        again: Option<Again>,
    ) -> Work<'a> {
        Work {
            budget: self,
            kept,
            stack: GrowingStack::new(STACK, Stacks::default()),
            reads: Vec::new(),
            stopped: None,
            frames: Vec::new(),
            handed,
            again,
            steps_again: 0,
        }
    }
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
}

/// One run of a computation: the budget it spends and the replies it
/// reads, its stack, the answers it read, and where it stopped.
pub struct Work<'a> {
    budget: &'a mut Budget,
    kept: &'a Kept,
    stack: GrowingStack,
    reads: Vec<Wanted>,
    /// The question the run stopped for: once it stopped, it reads no
    /// answer and takes no step.
    stopped: Option<Wanted>,
    /// The resume points the stop crossed, innermost first.
    frames: Vec<Frame>,
    /// What a frame taken up gave, for the call it stopped in.
    handed: Option<(Call, Result<Given, Wrong>)>,
    again: Option<Again>,
    steps_again: u64,
}

impl<'a> Work<'a> {
    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        if self.stopped.is_some() {
            return Err(Wrong::Stopped);
        }
        if self.again.is_some() {
            self.steps_again += 1;
        }
        match self.budget.steps.checked_sub(1) {
            Some(steps) => {
                self.budget.steps = steps;
                Ok(())
            }
            None => Err(Wrong::Bound),
        }
    }

    /// One level of a computation that nests, on a stack that grows:
    /// refused where the stack may grow no more.
    pub fn nested<T>(
        &mut self,
        level: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        deeper(self, |work| &mut work.stack, level).unwrap_or(Err(Wrong::Bound))
    }

    /// Notes that a stop crossed a resume point: `frame` is where its
    /// level goes on. The innermost is noted first.
    pub(crate) fn stopped_at(&mut self, frame: Frame) {
        debug_assert!(
            self.stopped.is_some(),
            "a frame noted where nothing stopped"
        );
        self.frames.push(frame);
    }

    /// What the call of a resume point gives, where this run takes up a
    /// frame that stopped in it: `is_call` says whether a call handed is
    /// this one. Once taken, it is handed no more.
    pub(crate) fn given(
        &mut self,
        is_call: impl FnOnce(&Call, &Kept) -> bool,
    ) -> Option<Result<Given, Wrong>> {
        let (call, _) = self.handed.as_ref()?;
        if !is_call(call, self.kept) {
            return None;
        }
        if matches!(self.again, Some(Again::Handed)) {
            self.again = None;
        }
        self.handed.take().map(|(_, given)| given)
    }

    /// The store the frames of this run keep their arrays in.
    pub(crate) fn kept(&self) -> &'a Kept {
        self.kept
    }

    /// Where the answers read from here on start.
    pub(crate) fn read_mark(&self) -> usize {
        self.reads.len()
    }

    /// The answers read since `mark`, each once, in the order read.
    pub(crate) fn reads_since(&self, store: &crate::values::Store, mark: usize) -> Reads {
        let mut reads: Vec<Wanted> = Vec::new();
        for wanted in &self.reads[mark..] {
            if !reads.contains(wanted) {
                reads.push(*wanted);
            }
        }
        store.reads(reads)
    }
}

/// `result`, its fault given to the caller to read, and what keeps a
/// computation from ending passed on: the budget spent, or a stop for an
/// answer. A caller that reads a fault as "no" reads it through this.
pub(crate) fn caught<T>(result: Result<T, Wrong>) -> Result<Result<T, Wrong>, Wrong> {
    match result {
        Err(halt @ (Wrong::Bound | Wrong::Stopped)) => Err(halt),
        result => Ok(result),
    }
}

impl Reader<'_, '_> {
    /// The answer of `wanted`, as the rule received it; where it holds no
    /// reply to it, the computation stops there.
    pub(crate) fn answered(self, work: &mut Work<'_>, wanted: Wanted) -> Result<ValueId, Wrong> {
        debug_assert!(
            work.stopped.is_none(),
            "a computation read on past a stop: {wanted:?} after {:?}",
            work.stopped
        );
        match work.budget.replies.get(&wanted, work.kept) {
            Some(answer) => {
                if let Some(Again::Read(stopped)) = work.again
                    && stopped == wanted
                {
                    work.again = None;
                }
                work.reads.push(wanted);
                Ok(answer)
            }
            None => {
                work.stopped = Some(wanted);
                Err(Wrong::Stopped)
            }
        }
    }

    /// Reads again the answers a kept value read: the first the rule
    /// holds no reply to stops the computation.
    pub(crate) fn read_again(self, work: &mut Work<'_>, reads: Reads) -> Result<(), Wrong> {
        for wanted in self.store().reads_of(reads) {
            self.answered(work, *wanted)?;
        }
        Ok(())
    }
}

/// What a run gave: the step's result, or what a frame gave for its call.
enum Ran<T> {
    Step(T),
    Frame(Call, Result<Given, Wrong>),
}

/// What `step` gives, a computation of a rule, on the rule's budget and
/// replies. Where it stops at a question the rule holds no reply to, the
/// question is asked, its reply added, and the frames of the stop taken
/// up, innermost first; then the step from its start, handed what the
/// outermost frame gave. So nothing it gives was decided while a
/// question was not answered. A refusal of a property that names no term
/// is placed at `at`, where there is one.
#[rule]
pub(crate) fn settled<'b, T, Step>(
    at: Option<Asked>,
    budget: Budget,
    step: Step,
    world: &World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Step: FnMut(&mut Work<'_>) -> T + Copy,
    T: std::fmt::Debug,
{
    let mut step = step;
    let mut budget = budget;
    world.computed.computations.add(1);
    // The frames still to take up, the innermost last.
    let mut frames: Array<Frame> = Array::new();
    let mut handed: Option<(Call, Result<Given, Wrong>)> = None;
    let mut again: Option<Again> = None;
    let mut stopped = false;
    loop {
        let (ran, stop) = {
            let mut work = budget.work(&world.kept, handed, again);
            let ran = match frames.read(world).last() {
                Some(frame) => Ran::Frame(frame.call(), frame.resume(world, &mut work)),
                None => Ran::Step(step(&mut work)),
            };
            world.computed.steps_again.add(work.steps_again);
            // The frame taken up is done with; a stop puts its new frames
            // in front of those left.
            frames = frames.prefix(frames.len().saturating_sub(1));
            let stop = work.stopped.map(|wanted| {
                let new = work.frames.drain(..).rev();
                (wanted, frames.extended(new, world))
            });
            (ran, stop)
        };
        handed = None;
        if let Some((wanted, left)) = stop {
            drop(ran);
            frames = left;
            if !stopped {
                world.computed.stopped.add(1);
                stopped = true;
            }
            if frames.is_empty() {
                world.computed.taken_again.add(1);
            }
            again = Some(Again::Read(wanted));
            let answer = answer_of(at, wanted, world).await?;
            budget.replies = budget.replies.insert(wanted, answer, world);
            continue;
        }
        match ran {
            Ran::Step(result) => {
                #[cfg(debug_assertions)]
                if stopped {
                    taken_again_whole(&budget, step, &result, world);
                }
                return Ok((budget, result));
            }
            Ran::Frame(call, given) => {
                handed = Some((call, given));
                again = Some(Again::Handed);
                if frames.is_empty() {
                    world.computed.taken_again.add(1);
                }
            }
        }
    }
}

/// Test builds: `step` taken again from its start with the replies a
/// computation that stopped ended with gives what taking its frames up
/// gave, and stops nowhere. A run that spent its budget is left out:
/// taken again, it may spend less.
#[cfg(debug_assertions)]
fn taken_again_whole<T: std::fmt::Debug>(
    budget: &Budget,
    mut step: impl FnMut(&mut Work<'_>) -> T,
    result: &T,
    world: &World<'_>,
) {
    if budget.steps == 0 {
        return;
    }
    let mut whole = Budget {
        steps: STEPS,
        replies: budget.replies,
    };
    let mut work = whole.work(&world.kept, None, None);
    let retaken = step(&mut work);
    assert!(
        work.stopped.is_none(),
        "a computation taken again from its start stopped at {:?}",
        work.stopped
    );
    let (retaken, result) = (format!("{retaken:?}"), format!("{result:?}"));
    assert!(
        retaken == result,
        "a computation taken up in place gave\n{result}\nand taken again from its start\n{retaken}"
    );
}

/// The weak head of a value where `read` reads it, as a step of the rule
/// (`settled`).
#[rule]
pub(crate) fn head_answered<'b>(
    at: Option<Asked>,
    budget: Budget,
    read: ReadUnder<Value>,
    world: &World<'b>,
) -> Result<(Budget, Result<Value, Wrong>), Refusal> {
    let reader = Reader::of(world, read);
    let value = read.subject;
    settled(
        at,
        budget,
        move |work: &mut Work<'_>| reader.weak_head(work, value),
        world,
    )
    .await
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
/// words of a fault, written once the rules ended. It holds no reply, so
/// it stops at the first answer it reads.
pub(crate) fn for_words<T>(read: impl FnOnce(&mut Work<'_>) -> T) -> T {
    read(&mut Budget::new().work(&Kept::new(), None, None))
}
