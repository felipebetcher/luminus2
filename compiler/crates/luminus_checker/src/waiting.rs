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
//! (`caught`), as it passes on the budget spent.
//!
//! **Resume points.** A call of a resume point (`Work::resume_point`)
//! records what it gave for the level around it: a comparison
//! (`convert.rs`), a closure evaluated, a head opened whole or one step
//! (`evaluate.rs`), the type of a value found (`propositions.rs`), and the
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
//! (`Reads`). A reader that finds it kept reads those answers again from
//! its own replies: the first it holds no reply to stops it, as a
//! computing reader would stop there first.
//!
//! Time: one lookup for each answer read, and one record for each call of
//! a resume point; for each question a rule asks for its computations,
//! the frames of the stop taken up, what lies between their calls taken
//! again. Space: the replies of each rule, the answers each kept value
//! read, and the frames of each stop with what their calls gave.

use luminus_rules::{Reason, Refusal, Value as _, ValueId, ask, rule};
use luminus_structures::{Array, Dictionary, GrowingStack, Handle, Kept, Stacks, Tally, deeper};

use crate::World;
use crate::convert::{ComparisonCall, Need};
use crate::evaluate::Reader;
use crate::features::properties::OfType;
use crate::layout::{LaidOut, Laying};
use crate::values::{Closure, ReadUnder, Value};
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
    /// Runs of a computation after it first stopped, and the
    /// instructions they took (`luminus_structures::thread_counts`).
    pub(crate) again_runs: Tally,
    pub(crate) again_instructions: Tally,
    /// Stops by where they read: a layout, a property, and an answer a
    /// kept value read again (`read_again`), of either.
    pub(crate) stops_layout: Tally,
    pub(crate) stops_property: Tally,
    pub(crate) stops_read_again: Tally,
    /// Stops a run waited for in place, its frames kept, and runs of
    /// `head_waited` taken again from their start for a stop in plain code.
    pub(crate) waited_in_place: Tally,
    /// Stops by the code that read: layout reading a layout, layout
    /// reading a class, conversion reading one value, conversion and
    /// equality reading a class; and, of those that read in start form,
    /// the stops where the run may not wait (`answered_start`).
    pub(crate) stops_at: [Tally; 5],
    pub(crate) waited_taken_again: Tally,
    /// Pauses taken up a second time as a trial, and those whose two
    /// takings up did not end alike (none, where frames copy).
    pub(crate) trials: Tally,
    pub(crate) trials_unlike: Tally,
}

/// Whether `head_answered` drives its run itself, so that a frame waits
/// in place for an answer (`head_waited`; `LUMINUS_WAIT` set at compile
/// time, with no records).
pub(crate) const WAIT: bool = option_env!("LUMINUS_WAIT").is_some() && !RECORDS;

/// Whether a resume point records what its call gave (`true`), so that
/// a stop takes up its frames; or records nothing (`LUMINUS_NO_RECORDS`
/// set at compile time), so that a stop takes the rule's step again from
/// its start. The measure of what the records cost.
pub(crate) const RECORDS: bool = option_env!("LUMINUS_NO_RECORDS").is_none();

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
    /// A closure evaluated where `read` reads.
    Evaluated {
        closure: Closure,
        read: ReadUnder<()>,
    },
    /// A value opened to its weak head where it is read.
    Opened(ReadUnder<Value>),
    /// A value opened one step where it is read.
    Stepped(ReadUnder<Value>),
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
            Call::Evaluated { closure, read } => Reader::of(world, read)
                .evaluated(work, closure)
                .map(Given::Value),
            Call::Opened(read) => Reader::of(world, read)
                .opened(work, read.subject)
                .map(Given::Value),
            Call::Stepped(read) => Reader::of(world, read)
                .stepped(work, read.subject)
                .map(Given::Found),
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
    Value(Value),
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

impl Recorded for Value {
    fn given(self) -> Given {
        Given::Value(self)
    }

    fn taken(given: Given) -> Value {
        match given {
            Given::Value(value) => value,
            _ => unreachable!("an evaluation handed back what another call gave"),
        }
    }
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
            made: Vec::new(),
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
    /// What the comparisons of this run need, in the order made
    /// (`convert.rs`): a comparison that fails drops what it made past
    /// its mark, so this is a stack, and a frame holds only its mark.
    made: Vec<Need>,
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
        if !RECORDS {
            return level(self);
        }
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
        if !RECORDS || self.handed == self.gave.len() {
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
        if !RECORDS {
            return Mark {
                records: 0,
                reads: 0,
                needs: 0,
            };
        }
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
        if !RECORDS {
            return;
        }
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
        if !RECORDS {
            return;
        }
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

    /// How many needs the comparisons of this run made so far.
    pub(crate) fn made(&self) -> usize {
        self.made.len()
    }

    /// A comparison needs `need`.
    pub(crate) fn make(&mut self, need: Need) {
        self.made.push(need);
    }

    /// The needs made before, handed back with a comparison.
    pub(crate) fn made_again(&mut self, needs: &[Need]) {
        self.made.extend_from_slice(needs);
    }

    /// The needs made past `from` dropped: the comparison that made them
    /// failed.
    pub(crate) fn forget_made(&mut self, from: usize) {
        self.made.truncate(from);
    }

    /// The needs made past `from`, taken out of the run.
    pub(crate) fn take_made(&mut self, from: usize) -> std::vec::Drain<'_, Need> {
        self.made.drain(from..)
    }

    /// `ended`, the needs those the call made past `from`.
    pub(crate) fn ended_made(&mut self, mark: Mark, gave: Result<Given, Wrong>, from: usize) {
        if !RECORDS {
            return;
        }
        let needs = self.made[from..].to_vec();
        self.ended(mark, gave, &needs);
    }

    /// The store the frames of this run keep their arrays in.
    pub(crate) fn kept(&self) -> &'a Kept {
        self.kept
    }

    /// Reads the answer of `wanted` where the rule holds a reply to it,
    /// as `Reader::answered` reads it; where it holds none, reads nothing
    /// and does not stop.
    pub(crate) fn read_now(&mut self, wanted: Wanted) -> bool {
        if self.budget.replies.get(&wanted, self.kept).is_none() {
            return false;
        }
        self.reads.push(wanted);
        true
    }

    /// The stop of a read undone, and what it read from `mark` on: the read
    /// is made again by a frame that waits (`evaluate.rs`).
    pub(crate) fn unstop(&mut self, mark: usize) {
        self.stopped = None;
        self.reads.truncate(mark);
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
                match wanted {
                    Wanted::Layout(_) => self.world.computed.stops_layout.add(1),
                    Wanted::Property(_) => self.world.computed.stops_property.add(1),
                }
                Err(Wrong::Stopped)
            }
        }
    }

    /// `answered` in start form: where the rule holds no reply and the run
    /// may wait (`pausable::may_wait`), the frame asks and waits in place
    /// for the reply, then reads it. A stop is counted at `site`
    /// (`Computed::stops_at`).
    pub(crate) fn answered_start(
        self,
        resume: crate::pausable::Resume,
        wanted: Wanted,
        site: usize,
    ) -> crate::pausable::Start<Result<ValueId, Wrong>> {
        let mark = resume.work().read_mark();
        let answer = self.answered(resume.work(), wanted);
        if !matches!(answer, Err(Wrong::Stopped)) {
            return crate::pausable::Start::Done(answer);
        }
        self.world.computed.stops_at[site].add(1);
        if !crate::pausable::may_wait(resume) {
            self.world.computed.stops_at[4].add(1);
            return crate::pausable::Start::Done(answer);
        }
        resume.work().unstop(mark);
        crate::pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: crate::pausable::Resume| -> Result<ValueId, Wrong> {
                crate::pausable::ask(resume, wanted);
                resume = yield crate::pausable::Signal::Pushed;
                self.answered(resume.work(), wanted)
            }
        })
    }

    /// Reads again the answers a kept value read: the first the rule
    /// holds no reply to stops the computation.
    pub(crate) fn read_again(self, work: &mut Work<'_>, reads: Reads) -> Result<(), Wrong> {
        for wanted in self.store().reads_of(reads) {
            if let Err(wrong) = self.answered(work, *wanted) {
                self.world.computed.stops_read_again.add(1);
                return Err(wrong);
            }
        }
        Ok(())
    }
}

/// One run of a level on a rule's budget and replies, or on none.
struct Run<T> {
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
) -> Run<T> {
    let around = luminus_structures::probe::began();
    let mut work = budget.work(kept, gave, again);
    let gave = level(&mut work);
    luminus_structures::probe::ended(around);
    let stop = work.stopped.map(|wanted| {
        let records = work.handed_from(0);
        (wanted, std::mem::take(&mut work.frames), records)
    });
    Run {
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
            let counted = stopped.then(luminus_structures::thread_counts);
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
            if let Some(before) = counted {
                let after = luminus_structures::thread_counts();
                world.computed.again_runs.add(1);
                world.computed.again_instructions.add(after.0 - before.0);
            }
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
    if WAIT {
        return waited(
            at,
            budget,
            move |resume| reader.weak_head_start(resume, value, true),
            world,
        )
        .await;
    }
    settled(
        at,
        budget,
        move |work: &mut Work<'_>| reader.weak_head(work, value),
        world,
    )
    .await
}

/// What `start` gives, a computation of a rule, its run driven by the
/// rule itself, so that a frame that reads an answer the rule holds no
/// reply to waits in place: the rule asks, adds the reply, and takes the
/// frames up where they stood, as bytes the world kept meanwhile. A stop
/// in plain code under the frames takes the step again from its start,
/// as `settled` does. `start` is a call in start form with nothing plain
/// between it and the rule.
#[rule]
pub(crate) fn waited<'b, T, Begin>(
    at: Option<Asked>,
    budget: Budget,
    start: Begin,
    world: &World<'b>,
) -> Result<(Budget, Result<T, Wrong>), Refusal>
where
    Begin: FnMut(crate::pausable::Resume) -> crate::pausable::Start<Result<T, Wrong>> + Copy,
    T: Copy + std::fmt::Debug,
{
    let mut start = start;
    let mut budget = budget;
    let mut paused: Option<crate::pausable::Paused> = None;
    let mut reads: Array<Wanted> = Array::new();
    let mut made: Array<Need> = Array::new();
    let mut stopped = false;
    world.computed.computations.add(1);
    loop {
        let counted = stopped.then(luminus_structures::thread_counts);
        let (driven, stop, kept_reads, kept_made) = {
            let mut work = budget.work(&world.kept, Array::new(), None);
            work.reads.extend_from_slice(reads.read(world));
            work.made.extend_from_slice(made.read(world));
            let driven = crate::pausable::drive_waiting(
                &mut work,
                &world.kept,
                paused.map(|paused| (paused, std::marker::PhantomData)),
                &mut start,
            );
            let stop = work.stopped;
            let kept_reads = Array::of(work.reads.iter().copied(), world);
            let kept_made = Array::of(work.made.iter().copied(), world);
            (driven, stop, kept_reads, kept_made)
        };
        if let Some(before) = counted {
            let after = luminus_structures::thread_counts();
            world.computed.again_runs.add(1);
            world.computed.again_instructions.add(after.0 - before.0);
        }
        let (wanted, waits) = match driven {
            crate::pausable::Driven::Done(Err(Wrong::Stopped)) => {
                (stop.expect("a stop names its question"), None)
            }
            crate::pausable::Driven::Done(result) => return Ok((budget, result)),
            crate::pausable::Driven::Waits(wanted, waits, _) => (wanted, Some(waits)),
        };
        if !stopped {
            world.computed.stopped.add(1);
            stopped = true;
        }
        match waits {
            Some(_) => world.computed.waited_in_place.add(1),
            None => world.computed.waited_taken_again.add(1),
        }
        paused = waits;
        (reads, made) = if waits.is_some() {
            (kept_reads, kept_made)
        } else {
            (Array::new(), Array::new())
        };
        let answer = answer_of(at, wanted, world).await?;
        budget.replies = budget.replies.insert(wanted, answer, world);
        // A trial: the paused stacks taken up from a copy, on a copy of the
        // budget, to their end or next pause; taken up again, they must end
        // the same way.
        if crate::pausable::TRIALS
            && let Some(waits) = paused
        {
            let ended = |driven: &crate::pausable::Driven<Result<T, Wrong>>| match driven {
                crate::pausable::Driven::Done(result) => format!("{result:?}"),
                crate::pausable::Driven::Waits(wanted, _, _) => format!("waits {wanted:?}"),
            };
            let mut endings = Vec::new();
            for _ in 0..2 {
                let mut copy = budget;
                let mut work = copy.work(&world.kept, Array::new(), None);
                work.reads.extend_from_slice(reads.read(world));
                work.made.extend_from_slice(made.read(world));
                let driven = crate::pausable::drive_waiting(
                    &mut work,
                    &world.kept,
                    Some((waits, std::marker::PhantomData)),
                    &mut start,
                );
                endings.push(ended(&driven));
            }
            world.computed.trials.add(1);
            if endings[0] != endings[1] {
                world.computed.trials_unlike.add(1);
            }
            debug_assert_eq!(endings[0], endings[1], "two takings up of one pause");
        }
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
