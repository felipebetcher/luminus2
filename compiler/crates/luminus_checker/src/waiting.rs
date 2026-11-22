//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`) and a property of a type
//! (`features/properties`). Each is a question of the engine, which a rule
//! answers by asking what it needs.
//!
//! A computation reads an answer in one of two ways, by how it is
//! written.
//!
//! **A waiting computation** (`#[waits]`: `evaluate.rs`) runs on the
//! frame stack of a run (`luminus_rules::runs`). It reads an answer as a
//! reply its rule received, or, where the rule holds none, asks the
//! question and waits in place for the answer (`Reader::reply`). The run
//! carries the rule's budget and replies (`Computing`, its state). A rule
//! that drives a run (`waited`) hands the engine the verb the run waits
//! on and takes the run up with the reply, its frames kept meanwhile as
//! bytes in the world's `Kept`: nothing in it runs twice. Test builds take
//! each pause up twice more from copies, which must end alike.
//!
//! **A plain computation** asks nothing: it runs inside a step of its
//! rule (`settled`), and nowhere else, on a `Work` that holds the rule's
//! budget and replies (`Budget`), one value the rule hands from step to
//! step. It stops at the first answer it reads that its rule holds no
//! reply to (`Reader::answered`): the read gives `Wrong::Stopped`, which
//! unwinds by `?`. A fault caught on the way passes a stop on (`caught`),
//! as it passes on the budget spent and an answer refused.
//!
//! The two meet in both directions. Plain code runs a waiting computation
//! as a run nested on the thread's stacks (`Work::driven`): where it
//! would wait, the run is dropped and the work stops for that answer. A
//! waiting computation runs plain code through `Reader::plain`: where it
//! stops, the run waits for the answer in place and takes the plain code
//! again from its start.
//!
//! **Resume points.** A call of a resume point (`Work::resume_point`)
//! records what it gave for the level around it: a comparison
//! (`convert.rs`), the type of a value found (`propositions.rs`), and the
//! step of a rule, around them all. A stop that crosses one notes
//! its frame: its call, which holds all its level reads but the replies,
//! and what the calls of resume points it made before the stop gave
//! (`Frame`). The rule asks the question, adds its reply, and takes the
//! frames up, innermost first, in one loop (`settled`): a frame takes its
//! level again from its start, and each call of a resume point it makes
//! is handed back what it gave, in order, with no step, then the call it
//! stopped in what the frame inside gave; each call handed back reads
//! again the answers it read, so what is kept around it reads them too.
//! So only what lies between the calls of resume points is taken again.
//! A frame that stops again puts its new frames in front of those left.
//!
//! The frames of a stop are frozen in one array of `Kept`, which has no
//! equality: a frame can be no question, no answer and no key. A level
//! taken again with the same replies, handed what its calls gave, makes
//! the same calls in the same order, since a computation is a pure
//! function of its replies; test builds take every computation that
//! stopped again from its start and compare the two (`settled`). So what
//! a rule says, and what it asks, follow from its question and the
//! replies it received, and from nothing another rule did.
//!
//! **What is kept for every rule** (`evaluate.rs`, the store's memos) is
//! what a computation that ended gave, with the answers it read
//! (`Reads`; in a run, `READS`). A reader that finds it kept reads those
//! answers again from its own replies: the first it holds no reply to
//! stops it, or makes it wait, as a computing reader would there first.
//!
//! Time: one lookup for each answer read, and one record for each call of
//! a resume point; for each question a rule asks for its plain
//! computations, the frames of the stop taken up, what lies between their
//! calls taken again; for each a run waits on, the copy of its frames out
//! and back. Space: the replies of each rule, the answers each kept value
//! read, the frames of each stop with what their calls gave, and the
//! bytes of each paused run.

use std::cell::RefCell;

use luminus_rules::{
    Driven, HoldsNoValues, Reason, Refusal, Run, Value as _, ValueId, Waitable, ask, drive, handed,
    rule, take_up, waits,
};
use luminus_structures::{Array, Dictionary, GrowingStack, Handle, Kept, Stacks, Tally, deeper};

use crate::World;
use crate::convert::{ComparisonCall, Need};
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
    /// Waits of runs in place (`waited`), and the trials of test builds:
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
}

/// The answers a kept value read, in the order it read them, each once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Handle<Box<[Wanted]>>>);

/// A resume point a stop crossed: its call, and what the calls of
/// resume points its level made before the stop gave, in order.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Frame {
    call: Call,
    gave: Array<Handed>,
}

/// What a call of a resume point gave, with the answers it read in the
/// order it read them and the needs of levels it made: handed back to the
/// call made again, which reads them again and makes them again.
#[derive(Clone, Copy, Debug)]
struct Handed {
    gave: Result<Given, Wrong>,
    reads: Array<Wanted>,
    needs: Array<Need>,
}

/// What a call of a resume point gave, in the run: the answers it read
/// and the needs it made are those of the run in these ranges.
#[derive(Clone, Copy, Debug)]
struct Record {
    gave: Result<Given, Wrong>,
    reads: (usize, usize),
    needs: (usize, usize),
}

/// Where the records, the answers read and the needs of a call of a
/// resume point start.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Mark {
    records: usize,
    reads: usize,
    needs: usize,
}

/// The call of a resume point, with all its level reads but the replies:
/// what takes its level again from its start.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Call {
    Comparison(ComparisonCall),
    /// The type of a value found where it is read.
    Typed(ReadUnder<Value>),
}

impl Call {
    /// What the level of this call gives, taken from its start, and the
    /// needs of levels it made.
    fn run(self, world: &World<'_>, work: &mut Work<'_>) -> (Result<Given, Wrong>, Vec<Need>) {
        let gave = match self {
            Call::Comparison(call) => {
                return match call.run(world, work) {
                    Ok((same, needs)) => (Ok(Given::Same(same)), needs),
                    Err(wrong) => (Err(wrong), Vec::new()),
                };
            }
            Call::Typed(read) => Reader::of(world, read)
                .typed(work, read.subject)
                .map(Given::Found),
        };
        (gave, Vec::new())
    }
}

/// What the call of a resume point gives.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Given {
    /// Whether two values compare.
    Same(bool),
    /// A value, where one is found.
    Found(Option<Value>),
}

impl Given {
    /// What a comparison gave.
    pub(crate) fn same(self) -> bool {
        match self {
            Given::Same(same) => same,
            _ => unreachable!("a comparison handed back what another call gave"),
        }
    }
}

/// What the level of a resume point gives, recorded as `Given`.
pub(crate) trait Recorded: Copy {
    fn given(self) -> Given;
    /// What a call of the same kind gave, handed back.
    fn taken(given: Given) -> Self;
}

impl Recorded for Option<Value> {
    fn given(self) -> Given {
        Given::Found(self)
    }

    fn taken(given: Given) -> Option<Value> {
        match given {
            Given::Found(found) => found,
            _ => unreachable!("a search handed back what another call gave"),
        }
    }
}

/// Where a run that takes up a stop is still short of where it stopped:
/// until it reads the answer it stopped for, or has handed back all its
/// frame's calls gave. Its steps are counted as run again.
#[derive(Clone, Copy, Debug)]
enum Again {
    Read(Wanted),
    Handing,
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

    /// A run that spends this budget, on a stack that grows, reading the
    /// replies in `kept`, handing back `gave` to its calls of resume
    /// points, in order.
    fn work<'a>(
        &'a mut self,
        kept: &'a Kept,
        gave: Array<Handed>,
        again: Option<Again>,
    ) -> Work<'a> {
        Work {
            budget: self,
            kept,
            stack: GrowingStack::new(STACK, Stacks::default()),
            reads: Vec::new(),
            stopped: None,
            frames: Vec::new(),
            records: Vec::new(),
            gave,
            needs: Vec::new(),
            handed: 0,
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
/// reads, its stack, the answers it read, what its calls of resume points
/// gave, and where it stopped.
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
    /// What the calls of resume points that ended gave, for each level
    /// still open, innermost last: a call that ends drops what its own
    /// calls gave and adds what it gave.
    records: Vec<Record>,
    /// What the calls of the frame this run takes up gave, and how many
    /// of them are handed back.
    gave: Array<Handed>,
    /// The needs of levels the calls recorded made, in the ranges of
    /// their records.
    needs: Vec<Need>,
    handed: usize,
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
        self.budget.spend()
    }

    /// One level of a computation that nests, on a stack that grows:
    /// refused where the stack may grow no more.
    pub fn nested<T>(
        &mut self,
        level: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        deeper(self, |work| &mut work.stack, level).unwrap_or(Err(Wrong::Bound))
    }

    /// A call of a resume point: what `level` gives, its level, recorded
    /// for the level around it. Where this run takes up a frame whose
    /// level made this call before it stopped, what it gave is handed
    /// back, and `level` is not run. A stop inside notes the frame of
    /// `call`.
    pub(crate) fn resume_point<T: Recorded>(
        &mut self,
        call: impl FnOnce() -> Call,
        level: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        if let Some((gave, _)) = self.handed_back() {
            return gave.map(T::taken);
        }
        let mark = self.mark();
        let result = level(self);
        match result {
            Err(Wrong::Stopped) => self.stopped_in(mark, call()),
            result => self.ended(mark, result.map(T::given), &[]),
        }
        result
    }

    /// What the next call of a resume point gave, and the needs it made,
    /// where this run takes up a frame whose level made it before it
    /// stopped: the answers it read are read again, and it is recorded
    /// again for the level around it.
    pub(crate) fn handed_back(&mut self) -> Option<(Result<Given, Wrong>, &'a [Need])> {
        if self.handed == self.gave.len() {
            return None;
        }
        let Handed { gave, reads, needs } = self.gave.read(self.kept)[self.handed];
        self.handed += 1;
        if self.handed == self.gave.len() && matches!(self.again, Some(Again::Handing)) {
            self.again = None;
        }
        let from = (self.reads.len(), self.needs.len());
        let needs = needs.read(self.kept);
        self.reads.extend_from_slice(reads.read(self.kept));
        self.needs.extend_from_slice(needs);
        self.records.push(Record {
            gave,
            reads: (from.0, self.reads.len()),
            needs: (from.1, self.needs.len()),
        });
        Some((gave, needs))
    }

    /// Where the records, the reads and the needs of a call of a resume
    /// point start.
    pub(crate) fn mark(&self) -> Mark {
        Mark {
            records: self.records.len(),
            reads: self.reads.len(),
            needs: self.needs.len(),
        }
    }

    /// A call of a resume point that ended, made at `mark`, making
    /// `needs`: what its own calls gave is dropped, and what it gave
    /// recorded.
    pub(crate) fn ended(&mut self, mark: Mark, gave: Result<Given, Wrong>, needs: &[Need]) {
        self.records.truncate(mark.records);
        self.needs.truncate(mark.needs);
        self.needs.extend_from_slice(needs);
        self.records.push(Record {
            gave,
            reads: (mark.reads, self.reads.len()),
            needs: (mark.needs, self.needs.len()),
        });
    }

    /// A stop crossed the call of a resume point made at `mark`: its frame
    /// is noted, with what its own calls gave. The innermost is noted
    /// first.
    pub(crate) fn stopped_in(&mut self, mark: Mark, call: Call) {
        debug_assert!(
            self.stopped.is_some(),
            "a frame noted where nothing stopped"
        );
        let gave = self.handed_from(mark.records);
        self.frames.push(Frame { call, gave });
    }

    /// The records from `from` on, with the answers each read, as a frame
    /// hands them back.
    fn handed_from(&mut self, from: usize) -> Array<Handed> {
        let (kept, reads, needs) = (self.kept, &self.reads, &self.needs);
        let handed = self.records.drain(from..).map(|record| Handed {
            gave: record.gave,
            reads: Array::of(reads[record.reads.0..record.reads.1].iter().copied(), kept),
            needs: Array::of(needs[record.needs.0..record.needs.1].iter().copied(), kept),
        });
        Array::of(handed, kept)
    }

    /// The store the frames of this run keep their arrays in.
    pub(crate) fn kept(&self) -> &'a Kept {
        self.kept
    }

    /// `call`, a waiting computation, run from plain code on the budget
    /// and replies of this work, as a run nested on top of the thread's
    /// stacks. Where it would wait for an answer, the run is dropped and
    /// the work stops for that answer: plain code is taken again, by its
    /// rule, with the reply (`settled`).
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
            again: self.again,
            steps_again: 0,
            taken_again: 0,
        };
        let (result, left) = match drive(self.kept, carried, call) {
            Driven::Done(result, left) => (result, left),
            Driven::Waits(_, paused) => (Err(Wrong::Stopped), paused.state()),
        };
        // A nested run never takes up, so it adds no reply.
        self.budget.steps = left.budget.steps;
        self.again = left.again;
        self.steps_again += left.steps_again;
        if matches!(result, Err(Wrong::Stopped)) {
            debug_assert!(
                left.waits_on.is_some(),
                "a run that waits names its question"
            );
            self.stopped = left.waits_on;
        }
        if reads_now() > floor {
            READS.with(|reads| self.reads.extend(reads.borrow_mut().drain(floor..)));
        }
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
    /// For the measure: where the run is short of where it stopped, the
    /// steps it runs again, and the plain levels it takes again.
    again: Option<Again>,
    steps_again: u64,
    taken_again: u64,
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

impl Computing {
    /// `level` run as plain code on what this run carries: what it gives,
    /// what it leaves the run, and the question it stopped for.
    fn ran<T>(
        mut self,
        kept: &Kept,
        level: impl FnOnce(&mut Work<'_>) -> Result<T, Wrong>,
    ) -> (Result<T, Wrong>, Computing, Option<Wanted>) {
        let mut work = self.budget.work(kept, Array::new(), self.again);
        let result = level(&mut work);
        let (stopped, again, steps_again) = (work.stopped, work.again, work.steps_again);
        READS.with(|reads| reads.borrow_mut().extend_from_slice(&work.reads));
        drop(work);
        self.again = again;
        self.steps_again += steps_again;
        (result, self, stopped)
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
            if let Some(Again::Read(stopped)) = computing.again
                && stopped == wanted
            {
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

    /// What `level`, a plain computation, gives where this run reads: run
    /// on the budget and replies the run carries. Where it stops for an
    /// answer, the run waits for it in place, and takes `level` again from
    /// its start.
    #[waits]
    pub(crate) fn plain<T, Level>(self, level: Level) -> Result<T, Wrong>
    where
        Level: Fn(&mut Work<'_>) -> Result<T, Wrong> + Copy,
    {
        let world = self.world;
        loop {
            let carried = run.state(|computing: &mut Computing| *computing);
            let (result, left, stopped) = carried.ran(&world.kept, level);
            run.state(|computing: &mut Computing| *computing = left);
            let wanted = match (result, stopped) {
                (Err(Wrong::Stopped), Some(wanted)) => wanted,
                (result, _) => return result,
            };
            self.reply(wanted).await?;
            run.state(|computing: &mut Computing| {
                computing.again = Some(Again::Read(wanted));
                computing.taken_again += 1;
            });
        }
    }
}

/// One run of a level on a rule's budget and replies, or on none.
struct RunOfLevel<T> {
    /// What the level gave; not read where it stopped.
    gave: T,
    /// The answers it read, in order.
    reads: Vec<Wanted>,
    /// Steps it ran again before it was back where it stopped.
    steps_again: u64,
    /// Where it stopped: the question, the frames of the resume points
    /// the stop crossed, innermost first, and what the level's own calls
    /// of resume points gave.
    stop: Option<(Wanted, Vec<Frame>, Array<Handed>)>,
}

/// `level` run once on `budget`, its calls of resume points handed back
/// `gave` in order: the one place a computation runs (`settled`,
/// `for_words`).
fn run<T>(
    budget: &mut Budget,
    kept: &Kept,
    (gave, again): (Array<Handed>, Option<Again>),
    level: impl FnOnce(&mut Work<'_>) -> T,
) -> RunOfLevel<T> {
    let mut work = budget.work(kept, gave, again);
    let gave = level(&mut work);
    let stop = work.stopped.map(|wanted| {
        let records = work.handed_from(0);
        (wanted, std::mem::take(&mut work.frames), records)
    });
    RunOfLevel {
        gave,
        reads: std::mem::take(&mut work.reads),
        steps_again: work.steps_again,
        stop,
    }
}

/// What a run of `settled` gave: the step's result, or what a frame's
/// call gave.
enum Ran<T> {
    Step(T),
    Frame(Result<Given, Wrong>, Vec<Need>),
}

/// What `step` gives, a computation of a rule, on the rule's budget and
/// replies. Where it stops at a question the rule holds no reply to, the
/// question is asked, its reply added, and the frames of the stop taken
/// up, innermost first, each handed what the one inside gave; then the
/// step, the outermost resume point, handed back what its calls gave. So
/// nothing it gives was decided while a question was not answered. A
/// refusal of a property that names no term is placed at `at`, where
/// there is one.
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
    // The frames still to take up, the innermost last, and what the
    // step's own calls gave before it stopped.
    let mut frames: Array<Frame> = Array::new();
    let mut step_gave: Array<Handed> = Array::new();
    let mut handed: Option<Handed> = None;
    let mut again: Option<Again> = None;
    let mut stopped = false;
    loop {
        let (ran, reads, stop) = {
            let frame = frames.read(world).last().copied();
            let mut gave = frame.map_or(step_gave, |frame| frame.gave);
            if let Some(handed) = handed {
                gave = gave.with(handed, world);
            }
            let run = run(
                &mut budget,
                &world.kept,
                (gave, again),
                |work| match frame {
                    Some(frame) => {
                        let (gave, needs) = frame.call.run(world, work);
                        Ran::Frame(gave, needs)
                    }
                    None => Ran::Step(step(work)),
                },
            );
            world.computed.steps_again.add(run.steps_again);
            // The frame taken up is done with; a stop notes its new frame,
            // then puts the new frames in front of those left.
            frames = frames.prefix(frames.len().saturating_sub(1));
            let stop = run.stop.map(|(wanted, mut new, records)| {
                match frame {
                    Some(frame) => new.push(Frame {
                        gave: records,
                        ..frame
                    }),
                    None => step_gave = records,
                }
                (wanted, frames.extended(new.into_iter().rev(), world))
            });
            (run.gave, run.reads, stop)
        };
        handed = None;
        if let Some((wanted, left)) = stop {
            drop((ran, reads));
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
                    taken_again_whole(&budget, step, (&result, &reads), world);
                }
                return Ok((budget, result));
            }
            Ran::Frame(gave, needs) => {
                handed = Some(Handed {
                    gave,
                    reads: Array::of(reads, world),
                    needs: Array::of(needs, world),
                });
                again = Some(Again::Handing);
                if frames.is_empty() {
                    world.computed.taken_again.add(1);
                }
            }
        }
    }
}

/// Test builds: `step` taken again from its start with the replies a
/// computation that stopped ended with gives what taking its frames up
/// gave, reads first the answers its last run read first, in the same
/// order, and stops nowhere. A run that spent its budget is left out:
/// taken again, it may spend less.
#[cfg(debug_assertions)]
fn taken_again_whole<T: std::fmt::Debug>(
    budget: &Budget,
    step: impl FnMut(&mut Work<'_>) -> T,
    (result, reads): (&T, &[Wanted]),
    world: &World<'_>,
) {
    if budget.steps == 0 {
        return;
    }
    let mut whole = Budget {
        steps: STEPS,
        replies: budget.replies,
    };
    let retaken = run(&mut whole, &world.kept, (Array::new(), None), step);
    assert!(
        retaken.stop.is_none(),
        "a computation taken again from its start stopped at {:?}",
        retaken.stop.map(|(wanted, _, _)| wanted)
    );
    let first = |reads: &[Wanted]| {
        let mut first: Vec<Wanted> = Vec::new();
        for wanted in reads {
            if !first.contains(wanted) {
                first.push(*wanted);
            }
        }
        first
    };
    let (retaken_reads, reads) = (first(&retaken.reads), first(reads));
    assert!(
        retaken_reads == reads,
        "a computation taken up in place read\n{reads:?}\nand taken again from its start\n{retaken_reads:?}"
    );
    let (retaken, result) = (format!("{:?}", retaken.gave), format!("{result:?}"));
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
    T: Copy + std::fmt::Debug,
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
        taken_again: 0,
    };
    let mut driven = drive(&world.kept, carried, begin());
    let mut stopped = false;
    loop {
        let (verb, mut paused) = match driven {
            Driven::Done(result, left) => {
                READS.with(|reads| reads.borrow_mut().truncate(floor));
                world.computed.steps_again.add(left.steps_again);
                world.computed.taken_again.add(left.taken_again);
                debug_assert!(
                    !matches!(result, Err(Wrong::Stopped)),
                    "a run that waits in place does not stop"
                );
                return match result {
                    Err(Wrong::Refused(refusal)) => Err(refusal),
                    result => Ok((left.budget, result)),
                };
            }
            Driven::Waits(verb, paused) => (verb, paused),
        };
        if !stopped {
            world.computed.stopped.add(1);
            stopped = true;
        }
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
        driven = take_up(&world.kept, paused, reply);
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
/// words of a fault, written once the rules ended. It runs as any other
/// (`run`), with no reply and no rule to ask, so it stops at the first
/// answer it reads, and gives the stop.
pub(crate) fn for_words<T>(
    read: impl FnOnce(&mut Work<'_>) -> Result<T, Wrong>,
) -> Result<T, Wrong> {
    let ran = run(&mut Budget::new(), &Kept::new(), (Array::new(), None), read);
    match ran.stop {
        Some(_) => Err(Wrong::Stopped),
        None => ran.gave,
    }
}
