//! The trace of a run: what the engine did, written for a person to read,
//! to the file the variable `LUMINUS_TRACE` names when the process
//! starts. It observes and never steers: nothing the engine reads is
//! written here, so a run traced answers what it answers untraced, in
//! every order.
//!
//! **What it writes.** A line for each step and for what a step did, each
//! of a class, as Lean's `trace.Meta.*` classes and GHC's
//! `-ddump-tc-trace` split a solver's trace:
//! - `run`: a run begins, begins again explaining, and ends, with its
//!   counts (`Counts`);
//! - `ask`, `answer`: a question asked, a run that answers its asker;
//! - `read`: a read answered, and with what (a fact, a hole's head or
//!   decision, a read at a barrier);
//! - `tell`: a hole told a value, a hole decided, a fact told;
//! - `hole`: a hole made, with what its maker said;
//! - `post`: an action posted;
//! - `group`: a group opened, kept into the group around, or ended;
//! - `choice`: a barrier's decision (a choice's run started, its trial
//!   opened, a hole frozen, a read answered "not proved", the stuck
//!   groups refused) and a trial that ends, kept or given up and why;
//! - `conflict`: a conflict met, in its group, on its class or fact, with
//!   what it comes from (explaining, the places and reads of its runs);
//! - `root`: each root of a refused block, its places and what the world
//!   says of it.
//!
//! A line is `trace`, then by tabs the run's label (the block of the
//! library or the program, `Machine::trace_as`), its order (`engine` or
//! the seed), its pass (`running` or `explaining`), the step, the class,
//! and what happened. A datum is written as the listing writes it
//! (`Rules::write`): a value as the language writes it, a hole `?n` by
//! the engine's number, which names one hole in one run, a place as the
//! world reads the source (`Runs::write_place`).
//!
//! **What it selects.** `LUMINUS_TRACE` is the file, then words: a class
//! keeps lines of the classes named; `block=NAME` keeps the runs labelled
//! `NAME`; `hole=N` keeps lines that name the hole `?N`; `has=TEXT` keeps
//! lines that hold `TEXT`, such as the name of a rule's question or
//! action. Words of one kind take any of them, words of two kinds both,
//! as the filters of the `tracing` crate's `EnvFilter` do. A word the
//! trace does not know stops the process, so a misspelt filter never
//! traces nothing silently.
//!
//! The lines of one run are kept in the run and written to the file in
//! one append where the run ends, or past `FLUSHED` bytes: runs on
//! several threads keep their lines apart. The variable is read once for
//! the process (`luminus_structures::recorded`, which the measure writes
//! through too).
//!
//! Cost: untraced, a test of an empty option at each step and at each
//! conflict met. Traced, each line written, with its data.

use std::any::TypeId;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::sync::OnceLock;

use luminus_rules::engine::{Answer, Owned, Posed, Posing, Reply, Rules, ValueId, Verb};
use luminus_rules::{Hole, Place, Refusal, Runs};

use crate::engine::{At, Engine, Target};
use crate::explanation::{ConflictOf, Met, Source, Sources, Subject, Waited};
use crate::groups::{BarrierStep, Decision, GroupKind, OwnStep};
use crate::store::GroupIndex;
use crate::tasks::{Frame, Origin, Plan, Task};

/// The variable that names the file and selects what is traced.
pub(crate) const VARIABLE: &str = "LUMINUS_TRACE";

/// The bytes of lines a run keeps before it writes them.
const FLUSHED: usize = 1 << 22;

/// A class of lines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Class {
    Run,
    Ask,
    Answer,
    Read,
    Tell,
    Hole,
    Post,
    Group,
    Choice,
    Conflict,
    Root,
}

impl Class {
    const ALL: [Class; 11] = [
        Class::Run,
        Class::Ask,
        Class::Answer,
        Class::Read,
        Class::Tell,
        Class::Hole,
        Class::Post,
        Class::Group,
        Class::Choice,
        Class::Conflict,
        Class::Root,
    ];

    fn name(self) -> &'static str {
        match self {
            Class::Run => "run",
            Class::Ask => "ask",
            Class::Answer => "answer",
            Class::Read => "read",
            Class::Tell => "tell",
            Class::Hole => "hole",
            Class::Post => "post",
            Class::Group => "group",
            Class::Choice => "choice",
            Class::Conflict => "conflict",
            Class::Root => "root",
        }
    }
}

/// What the variable selects: the file, and the words of each kind; a
/// kind with no word takes everything.
struct Selection {
    file: PathBuf,
    classes: Vec<Class>,
    blocks: Vec<String>,
    holes: Vec<String>,
    texts: Vec<String>,
}

/// The selection the variable makes, read once; none where it is unset.
fn selection() -> Option<&'static Selection> {
    static SELECTION: OnceLock<Option<Selection>> = OnceLock::new();
    SELECTION
        .get_or_init(|| {
            let variable = std::env::var(VARIABLE).ok()?;
            Some(selected(&variable).unwrap_or_else(|word| {
                let classes: Vec<&str> = Class::ALL.iter().map(|class| class.name()).collect();
                panic!(
                    "{VARIABLE}: `{word}` is no word of a trace: the file, then classes \
                     ({}), block=NAME, hole=N, has=TEXT",
                    classes.join(", ")
                )
            }))
        })
        .as_ref()
}

/// The selection `variable` writes, or the first word it does not know.
fn selected(variable: &str) -> Result<Selection, String> {
    let mut words = variable.split_whitespace();
    let file = words.next().ok_or_else(String::new)?;
    let mut selection = Selection {
        file: PathBuf::from(file),
        classes: Vec::new(),
        blocks: Vec::new(),
        holes: Vec::new(),
        texts: Vec::new(),
    };
    for word in words {
        if let Some(block) = word.strip_prefix("block=") {
            selection.blocks.push(block.to_owned());
        } else if let Some(hole) = word.strip_prefix("hole=") {
            let number: u32 = hole.trim_start_matches('?').parse().map_err(|_| word)?;
            selection.holes.push(format!("?{number}"));
        } else if let Some(text) = word.strip_prefix("has=") {
            selection.texts.push(text.to_owned());
        } else {
            let class = Class::ALL
                .into_iter()
                .find(|class| class.name() == word)
                .ok_or(word)?;
            selection.classes.push(class);
        }
    }
    Ok(selection)
}

/// What `write` writes, with each hole by its number. A writer that
/// panics, a fault of the trace and not of the run, writes that it did,
/// and the run goes on as it would untraced.
fn written(write: impl FnOnce(&mut String)) -> String {
    let mut out = String::new();
    let wrote = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        luminus_rules::engine::writing(|| write(&mut out));
    }));
    if wrote.is_err() {
        out.push_str("‹a writer of the trace panicked›");
    }
    out
}

/// Whether the variable chooses a trace of any run.
pub(crate) fn chosen() -> bool {
    selection().is_some()
}

/// Whether `line` names the hole written `hole`, and no hole whose number
/// it begins.
fn names_hole(line: &str, hole: &str) -> bool {
    line.match_indices(hole).any(|(at, _)| {
        !line[at + hole.len()..]
            .chars()
            .next()
            .is_some_and(|next| next.is_ascii_digit())
    })
}

/// The line of a task's step, before the task has its reply.
struct Pending {
    /// The task whose step it is.
    task: u32,
    step: u64,
    class: Class,
    text: String,
    /// The kind of a reply that is a word, where the step knows it.
    kind: Option<TypeId>,
    /// Whether the line says what the step read already.
    replied: bool,
}

/// The trace of one run: its label, its order and pass, and its lines not
/// yet written.
pub(crate) struct Trace {
    selection: &'static Selection,
    label: String,
    order: String,
    explaining: bool,
    lines: String,
    /// The line of the task's step being taken, written once the step has
    /// given the task its reply, or before any other line.
    pending: Option<Pending>,
}

impl Trace {
    /// The trace of a run labelled `label` (none for a run no caller
    /// labels), where the variable selects it.
    pub(crate) fn chosen(label: Option<&str>, order: Option<u64>) -> Option<Box<Trace>> {
        let selection = selection()?;
        let taken = match label {
            Some(label) => {
                selection.blocks.is_empty()
                    || label
                        .split(',')
                        .any(|name| selection.blocks.iter().any(|block| block == name))
            }
            None => selection.blocks.is_empty(),
        };
        taken.then(|| {
            Box::new(Trace {
                selection,
                label: label.unwrap_or("-").to_owned(),
                order: order.map_or_else(|| "engine".to_owned(), |seed| seed.to_string()),
                explaining: false,
                lines: String::new(),
                pending: None,
            })
        })
    }

    /// The run's order is the one drawn from `seed`.
    pub(crate) fn drawn(&mut self, seed: u64) {
        self.order = seed.to_string();
    }

    /// The run begins again, explaining.
    pub(crate) fn explaining(&mut self) {
        self.explaining = true;
    }

    fn wants(&self, class: Class) -> bool {
        self.selection.classes.is_empty() || self.selection.classes.contains(&class)
    }

    /// `text` of `class`, at step `step`, kept where the selection takes it.
    fn line(&mut self, step: u64, class: Class, text: &str) {
        self.write_pending();
        self.written(step, class, text);
    }

    fn written(&mut self, step: u64, class: Class, text: &str) {
        let selection = self.selection;
        if !self.wants(class)
            || !(selection.holes.is_empty()
                || selection.holes.iter().any(|hole| names_hole(text, hole)))
            || !(selection.texts.is_empty()
                || selection
                    .texts
                    .iter()
                    .any(|held| text.contains(held.as_str())))
        {
            return;
        }
        let pass = if self.explaining {
            "explaining"
        } else {
            "running"
        };
        let _ = writeln!(
            self.lines,
            "trace\t{}\t{}\t{pass}\t{step}\t{}\t{text}",
            self.label,
            self.order,
            class.name()
        );
        if self.lines.len() > FLUSHED {
            self.append();
        }
    }

    fn write_pending(&mut self) {
        if let Some(pending) = self.pending.take() {
            self.written(pending.step, pending.class, &pending.text);
        }
    }

    /// The lines kept dropped: a trace replaced before its run began.
    pub(crate) fn forget(&mut self) {
        self.pending = None;
        self.lines.clear();
    }

    /// The lines kept, appended to the file.
    pub(crate) fn flush(&mut self) {
        self.write_pending();
        self.append();
    }

    /// The lines kept, the pending one aside, appended to the file.
    fn append(&mut self) {
        if !self.lines.is_empty() {
            luminus_structures::append(&self.selection.file, &self.lines);
            self.lines.clear();
        }
    }
}

impl Drop for Trace {
    fn drop(&mut self) {
        self.flush();
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    // ------------------------------------------------------------ writing

    /// A datum of the kind `kind`, as the listing writes it.
    fn written_datum(&self, kind: TypeId, word: ValueId) -> String {
        written(|out| {
            self.reading
                .rules
                .write(kind, word, self.reading.world, out);
        })
    }

    fn written_posed(&self, posed: Posed) -> String {
        self.written_datum(posed.kind(), posed.word())
    }

    /// A value of the language's solution.
    fn written_value(&self, value: ValueId) -> String {
        match self.reading.solution {
            Some(kind) => self.written_datum(kind, value),
            None => "a value".to_owned(),
        }
    }

    fn written_erased(&self, datum: luminus_rules::Erased) -> String {
        let (kind, word) = luminus_rules::engine::parts_of(datum);
        self.written_datum(kind, word)
    }

    fn written_hole(hole: Hole) -> String {
        format!("?{}", luminus_rules::engine::number(hole))
    }

    fn written_fact(&self, fact: Owned) -> String {
        self.written_datum(fact.kind(), luminus_rules::engine::form_of(fact))
    }

    fn written_fact_value(&self, fact: Owned, value: ValueId) -> String {
        let holds = self.reading.rules.fact_holds(fact.kind());
        self.written_datum(holds, value)
    }

    fn written_place(&self, place: Option<Place>) -> String {
        match place {
            Some(place) => written(|out| self.reading.world.write_place(place, out)),
            None => "no place".to_owned(),
        }
    }

    fn written_refusal(&self, refusal: Refusal) -> String {
        written(|out| self.reading.world.write_refusal(refusal, out))
    }

    /// The kind of `question`'s answer, where it is a question.
    fn answer_kind(&self, question: Posed) -> Option<TypeId> {
        match self.posing(question) {
            Some(Posing::Question { answer, .. }) => Some(answer),
            _ => None,
        }
    }

    /// An answer of the kind `kind`, or the refusal.
    fn written_answer(&self, kind: Option<TypeId>, answer: Answer) -> String {
        match (answer, kind) {
            (Ok(word), Some(kind)) => self.written_datum(kind, word),
            (Ok(_), None) => "done".to_owned(),
            (Err(refusal), _) => format!("refused: {}", self.written_refusal(refusal)),
        }
    }

    fn written_target(&self, target: Target) -> String {
        match target {
            Target::Hole(hole) => Self::written_hole(hole),
            Target::Fact(fact) => self.written_fact(fact),
        }
    }

    fn written_group(&self, at: At) -> String {
        match at.block {
            0 => format!("g{}", at.group.0),
            block => format!("b{block}.g{}", at.group.0),
        }
    }

    /// A group, with the choice whose trial its attempt is, where it is in
    /// one.
    fn written_in(&self, at: At) -> String {
        let attempt = At {
            block: at.block,
            group: self.store(at.block).attempt_of(at.group),
        };
        let mut written = self.written_group(at);
        if self.exists(attempt)
            && let GroupKind::Trial(action) = self.work(attempt).kind
        {
            let _ = write!(
                written,
                " (trial {} of {})",
                self.written_group(attempt),
                self.written_posed(action)
            );
        }
        written
    }

    /// What `task`'s run runs: the question or action whose rule it is in,
    /// else the innermost question open above it, else what started it;
    /// and where it stands.
    fn written_run(&self, task: &Task) -> String {
        let running = task
            .run
            .and_then(|run| run.rule)
            .map(|rule| rule.posed)
            .or_else(|| task.asked.last().map(|(question, _)| *question));
        let run = match (running, task.origin) {
            (Some(posed), _) | (None, Origin::Performing(posed)) => self.written_posed(posed),
            (None, Origin::Equating(_)) => "the equation".to_owned(),
            (None, Origin::Own) => "the block".to_owned(),
        };
        format!(
            "[{} {run} @ {}]",
            self.written_group(task.group),
            self.written_place(self.run_place(task))
        )
    }

    // ------------------------------------------------------------ the lines

    fn trace_line(&mut self, class: Class, text: &str) {
        let step = self.steps;
        if let Some(trace) = &mut self.trace {
            trace.line(step, class, text);
        }
    }

    fn tracing(&self, class: Class) -> bool {
        self.trace.as_ref().is_some_and(|trace| trace.wants(class))
    }

    /// A line of the run as a whole.
    pub(crate) fn trace_run(&mut self, text: &str) {
        if self.tracing(Class::Run) {
            self.trace_line(Class::Run, text);
        }
    }

    /// Each store keeps the conflicts it meets for the trace, where the run
    /// is traced.
    pub(crate) fn trace_stores(&mut self) {
        if self.trace.is_none() {
            return;
        }
        for block in &mut self.state.blocks {
            block.store.traced.get_or_insert_with(Vec::new);
        }
    }

    /// The step `plan` of the task at `id`, about to be taken: its line is
    /// written once the task has its reply (`trace_reply`).
    pub(crate) fn trace_task(&mut self, id: u32, plan: Plan) {
        let task = self.task(id);
        let replied = matches!(plan, Plan::Read(_) | Plan::Frozen(..));
        let (class, what, reply) = match plan {
            Plan::Return => {
                let Program::Ret(answer) = task.program else {
                    return;
                };
                let question = match task.stack.last() {
                    Some(Frame::Back { asked, .. }) => {
                        task.asked.get(*asked).map(|(question, _)| *question)
                    }
                    Some(Frame::Round { question, .. } | Frame::Require(question, _)) => {
                        Some(*question)
                    }
                    Some(Frame::Block(block)) => Some(self.state.blocks[*block as usize].posed),
                    _ => None,
                };
                let what = match question {
                    Some(question) => format!(
                        "{} answers {}",
                        self.written_posed(question),
                        self.written_answer(self.answer_kind(question), answer)
                    ),
                    None => format!("ends: {}", self.written_answer(None, answer)),
                };
                (Class::Answer, what, None)
            }
            Plan::Ask(question) => (
                Class::Ask,
                format!("ask {}", self.written_posed(question)),
                None,
            ),
            Plan::Require(question, required) => (
                Class::Ask,
                format!(
                    "require {} = {}",
                    self.written_posed(question),
                    self.written_answer(self.answer_kind(question), Ok(required))
                ),
                None,
            ),
            Plan::Read(reply) => {
                let what = match task.program {
                    Program::Verb(Verb::AtLeast(fact, value)) => format!(
                        "read {} at least {}: held",
                        self.written_fact(fact),
                        self.written_fact_value(fact, value)
                    ),
                    Program::Verb(Verb::FinalValue(fact)) => {
                        let value = match reply {
                            Reply::Value(value) => self.written_fact_value(fact, value),
                            _ => String::new(),
                        };
                        format!("read {}: {value}", self.written_fact(fact))
                    }
                    Program::Verb(Verb::Head(hole)) => format!(
                        "read the head of {}: decided {}",
                        Self::written_hole(hole),
                        self.written_reply(reply, None)
                    ),
                    Program::Verb(Verb::Bound(decided)) => format!(
                        "read the decision of {}: {}",
                        Self::written_hole(decided.hole()),
                        self.written_reply(reply, None)
                    ),
                    _ => "read".to_owned(),
                };
                (Class::Read, what, None)
            }
            Plan::Frozen(at, reply) => {
                let target = crate::tasks::barrier_target(task.program)
                    .map_or_else(String::new, |target| self.written_target(target));
                (
                    Class::Read,
                    format!(
                        "read {target} as {} froze it: {}",
                        self.written_group(at),
                        self.written_reply(reply, None)
                    ),
                    None,
                )
            }
            Plan::Head(hole, _, _) => (
                Class::Read,
                format!("read the head of {}", Self::written_hole(hole.hole())),
                None,
            ),
            Plan::Make(hole) => (
                Class::Hole,
                format!(
                    "make {}: {}",
                    Self::written_hole(hole),
                    self.written_erased(self.reading.holes.description(hole))
                ),
                None,
            ),
            Plan::Tell(hole, value) => (
                Class::Tell,
                format!(
                    "tell {} = {}",
                    Self::written_hole(hole),
                    self.written_value(value)
                ),
                None,
            ),
            Plan::Unmeasured(value) => (
                Class::Tell,
                format!("tell a value unmeasured: {}", self.written_value(value)),
                None,
            ),
            Plan::TellFact(fact, value, told) => (
                Class::Tell,
                format!(
                    "tell {} at least {} ({told:?})",
                    self.written_fact(fact),
                    self.written_fact_value(fact, value)
                ),
                None,
            ),
            Plan::Decide(decided, value) => (
                Class::Tell,
                format!(
                    "decide {} = {}",
                    Self::written_hole(decided.hole()),
                    self.written_value(value)
                ),
                None,
            ),
            Plan::Post(action) => (
                Class::Post,
                format!("post {}", self.written_posed(action)),
                None,
            ),
            Plan::Open => (Class::Group, "open an attempt".to_owned(), None),
            Plan::KnownBy(until) => (
                Class::Read,
                format!("read until {}", self.written_until(until)),
                None,
            ),
        };
        if !self.tracing(class) {
            return;
        }
        let text = format!("{what}  {}", self.written_run(task));
        let step = self.steps;
        if let Some(trace) = &mut self.trace {
            trace.write_pending();
            trace.pending = Some(Pending {
                task: id,
                step,
                class,
                text,
                kind: reply,
                replied,
            });
        }
    }

    /// The stage a frame names: a choice, a kind of fallback, or every
    /// choice.
    fn written_until(&self, until: luminus_rules::Until) -> String {
        match until {
            luminus_rules::Until::Choice(action) => self.written_posed(action),
            luminus_rules::Until::Fallback(kind) => {
                format!(
                    "the fallback of stage {:?}",
                    self.reading.rules.fallback_stage(kind)
                )
            }
            luminus_rules::Until::EveryChoice => "every choice".to_owned(),
        }
    }

    /// A reply, of the kind `kind` where it is a word.
    fn written_reply(&self, reply: Reply, kind: Option<TypeId>) -> String {
        match reply {
            Reply::Datum(datum) => self.written_erased(datum),
            Reply::Value(value) => kind.map_or_else(
                || "a value".to_owned(),
                |kind| self.written_datum(kind, value),
            ),
            Reply::NotKnown => "not known".to_owned(),
            Reply::Answer(answer) | Reply::Ended(answer) => self.written_answer(kind, answer),
            Reply::Made(hole) => Self::written_hole(hole),
            Reply::Start | Reply::Done | Reply::Run => "done".to_owned(),
        }
    }

    /// The task whose step is being taken goes on with `reply`: its line
    /// says it.
    pub(crate) fn trace_reply(&mut self, id: u32, reply: Reply) {
        let Some(trace) = &mut self.trace else {
            return;
        };
        let Some(mut pending) = trace.pending.take_if(|pending| pending.task == id) else {
            return;
        };
        let silent = matches!(
            reply,
            Reply::Start | Reply::Done | Reply::Run | Reply::Made(_)
        );
        if !pending.replied && !silent {
            let written = self.written_reply(reply, pending.kind);
            pending.text = match pending.text.split_once("  [") {
                Some((what, run)) => format!("{what}: {written}  [{run}"),
                None => format!("{}: {written}", pending.text),
            };
        }
        pending.replied = true;
        if let Some(trace) = &mut self.trace {
            trace.pending = Some(pending);
        }
    }

    /// A group's decision, about to be taken.
    pub(crate) fn trace_decision(&mut self, at: At, decision: &Decision) {
        let (class, what) = match decision {
            Decision::Own(step) => match *step {
                OwnStep::Candidate(_, action) => (
                    Class::Choice,
                    format!("try a candidate of {}", self.written_posed(action)),
                ),
                OwnStep::End(_) => return,
                OwnStep::Leave(_, answer) => {
                    let block = self.state.blocks[at.block as usize].posed;
                    (
                        Class::Group,
                        format!(
                            "the block leaves: {}",
                            self.written_answer(self.answer_kind(block), answer)
                        ),
                    )
                }
                OwnStep::Keep(_) => (Class::Group, "kept into the group around".to_owned()),
                OwnStep::Unanswered(refusal, action) => (
                    Class::Choice,
                    format!(
                        "{} found no answer: {}",
                        self.written_posed(action),
                        self.written_refusal(refusal)
                    ),
                ),
                OwnStep::Again(question, _) => (
                    Class::Group,
                    format!("the round of {} again", self.written_posed(question)),
                ),
            },
            Decision::Barrier(step) => match step {
                BarrierStep::Start(group, action) => (
                    Class::Choice,
                    format!(
                        "start the choice {} in {} @ {}",
                        self.written_posed(*action),
                        self.written_group(*group),
                        self.written_place(self.place_of(*action))
                    ),
                ),
                BarrierStep::Open(id) => {
                    let action = crate::tasks::choice_run(self.task(*id));
                    (
                        Class::Choice,
                        format!(
                            "open the trial of {}",
                            action.map_or_else(String::new, |action| self.written_posed(action))
                        ),
                    )
                }
                BarrierStep::Freeze(frozen) => {
                    let targets: Vec<String> = frozen
                        .iter()
                        .map(|(group, target)| {
                            format!(
                                "{} in {}",
                                self.written_target(*target),
                                self.written_group(*group)
                            )
                        })
                        .collect();
                    (Class::Choice, format!("freeze {}", targets.join(", ")))
                }
                BarrierStep::NotKnown(id, until) => {
                    let task = self.task(*id);
                    let target = crate::tasks::barrier_target(task.program)
                        .map_or_else(String::new, |target| self.written_target(target));
                    (
                        Class::Choice,
                        format!(
                            "not known by {}: {target}  {}",
                            self.written_until(*until),
                            self.written_run(task)
                        ),
                    )
                }
                BarrierStep::Refuse(groups, waiting) => {
                    let groups: Vec<String> =
                        groups.iter().map(|at| self.written_in(*at)).collect();
                    let choices: Vec<String> = waiting
                        .iter()
                        .filter_map(|id| crate::tasks::choice_run(self.task(*id)))
                        .map(|action| self.written_posed(action))
                        .collect();
                    (
                        Class::Choice,
                        format!(
                            "refuse the stuck groups [{}], give up the waiting choices [{}]",
                            groups.join(", "),
                            choices.join(", ")
                        ),
                    )
                }
            },
        };
        if self.tracing(class) {
            let text = format!("in {}: {what}", self.written_in(at));
            self.trace_line(class, &text);
        }
    }

    /// A group opened inside `up`.
    pub(crate) fn trace_opened(&mut self, at: At, up: At) {
        let (class, kind) = match &self.work(at).kind {
            GroupKind::Trial(action) => (
                Class::Choice,
                format!("the trial of {}", self.written_posed(*action)),
            ),
            GroupKind::Round { question, .. } => (
                Class::Group,
                format!("a round of {}", self.written_posed(*question)),
            ),
            kind => (Class::Group, format!("{kind:?}").to_lowercase()),
        };
        if self.tracing(class) {
            let text = format!(
                "open {}, {kind}, in {} @ {}",
                self.written_group(at),
                self.written_in(up),
                self.written_place(self.work(at).opened_at)
            );
            self.trace_line(class, &text);
        }
    }

    /// `at` ends with `answer`, before it is cleared.
    pub(crate) fn trace_ended(&mut self, at: At, answer: Answer) {
        let (class, what) = match &self.work(at).kind {
            GroupKind::Trial(action) => (
                Class::Choice,
                format!(
                    "the trial {} of {} {}",
                    self.written_group(at),
                    self.written_posed(*action),
                    match answer {
                        Ok(_) => "ends".to_owned(),
                        Err(refusal) => format!("is given up: {}", self.written_refusal(refusal)),
                    }
                ),
            ),
            GroupKind::Block => {
                let block = self.state.blocks[at.block as usize].posed;
                (
                    Class::Group,
                    format!(
                        "the block ends: {}",
                        self.written_answer(self.answer_kind(block), answer)
                    ),
                )
            }
            _ => (
                Class::Group,
                format!(
                    "{} ends: {}",
                    self.written_in(at),
                    self.written_answer(None, answer)
                ),
            ),
        };
        if self.tracing(class) {
            self.trace_line(class, &what);
        }
    }

    /// The end of a step: its task's line, and the conflicts each store
    /// met in it.
    pub(crate) fn trace_step_ends(&mut self) {
        let Some(trace) = &mut self.trace else {
            return;
        };
        trace.write_pending();
        for block in 0..self.state.blocks.len() {
            let Some(met) = self.state.blocks[block]
                .store
                .traced
                .as_mut()
                .map(std::mem::take)
            else {
                continue;
            };
            if !self.tracing(Class::Conflict) {
                continue;
            }
            let block = u32::try_from(block).expect("fewer than 2^32 blocks");
            for (group, conflict) in met {
                let text = self.written_conflict(block, group, &conflict);
                self.trace_line(Class::Conflict, &text);
            }
        }
    }

    fn written_conflict(
        &self,
        block: u32,
        group: GroupIndex,
        conflict: &ConflictOf<crate::engine::Words<'w, W, R>>,
    ) -> String {
        let at = At { block, group };
        let place = if self.exists(at) {
            self.written_in(at)
        } else {
            self.written_group(at)
        };
        let mut text = format!("in {place}: {}", self.written_met(&conflict.met));
        if let Some(on) = conflict.on {
            let _ = write!(text, " on {}", self.written_subject(on));
        }
        let sources = self.written_sources(block, conflict.from);
        if !sources.is_empty() {
            let _ = write!(text, "; from {sources}");
        }
        text
    }

    fn written_subject(&self, subject: Subject<ValueId, Owned>) -> String {
        match subject {
            Subject::Value(value) => self.written_value(value),
            Subject::Fact(fact) => self.written_fact(fact),
        }
    }

    /// The sources a list holds: the places of the runs, what they read,
    /// and the conflicts they come after.
    fn written_sources(&self, block: u32, from: Sources) -> String {
        let written: Vec<String> = self.state.blocks[block as usize]
            .store
            .sources
            .list(from)
            .into_iter()
            .map(|source| match source {
                Source::Run(place) => format!("a run @ {}", self.written_place(place)),
                Source::Read(subject) => format!("a read of {}", self.written_subject(subject)),
                Source::AfterConflict => "a conflict before".to_owned(),
            })
            .collect();
        written.join(", ")
    }

    fn written_met(&self, met: &Met<ValueId, Owned, Hole>) -> String {
        match met {
            Met::Clash(fact) => format!("the fact {} clashes", self.written_fact(*fact)),
            Met::Unequal { hole, refused } => format!(
                "unequal{}{}",
                hole.map_or_else(String::new, |hole| format!(
                    " at {}",
                    Self::written_hole(hole)
                )),
                refused.map_or_else(String::new, |refused| format!(
                    ", the equation refused: {}",
                    self.written_refusal(refused)
                ))
            ),
            Met::Unmet {
                question,
                required,
                given,
            } => {
                let kind = self.answer_kind(*question);
                format!(
                    "{} required {}, answered {}",
                    self.written_posed(*question),
                    self.written_answer(kind, Ok(*required)),
                    self.written_answer(kind, *given)
                )
            }
            Met::Cycle(hole) => format!("a cycle through {}", Self::written_hole(*hole)),
            Met::Stuck(waited) => {
                let waited: Vec<String> = waited
                    .iter()
                    .map(|target| match target {
                        Waited::Fact(fact) => self.written_fact(*fact),
                        Waited::Hole(hole) => format!(
                            "{} ({})",
                            Self::written_hole(*hole),
                            self.written_erased(self.reading.holes.description(*hole))
                        ),
                    })
                    .collect();
                format!("stuck, waiting on [{}]", waited.join(", "))
            }
            Met::Unanswered { action, refused } => format!(
                "{} found no answer: {}",
                self.written_posed(*action),
                self.written_refusal(*refused)
            ),
            Met::GivenUp => "the block answered the engine's refusal".to_owned(),
        }
    }

    /// A root of `block`'s explanation: what met, its places, and what the
    /// world said of it.
    pub(crate) fn trace_root(
        &mut self,
        block: u32,
        met: &Met<ValueId, Owned, Hole>,
        places: &[Option<Place>],
        said: Refusal,
    ) {
        if !self.tracing(Class::Root) {
            return;
        }
        let places: Vec<String> = places
            .iter()
            .map(|place| self.written_place(*place))
            .collect();
        let text = format!(
            "{}: {} @ [{}]; said: {}",
            self.written_group(At {
                block,
                group: self.store(block).block(),
            }),
            self.written_met(met),
            places.join(", "),
            self.written_refusal(said)
        );
        self.trace_line(Class::Root, &text);
    }

    /// What the trace keeps, written to its file.
    pub(crate) fn trace_flush(&mut self) {
        if let Some(trace) = &mut self.trace {
            trace.flush();
        }
    }
}

use crate::tasks::Program;
