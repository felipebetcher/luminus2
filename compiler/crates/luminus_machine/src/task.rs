//! The step of a task (Machine.v "the step of a task").
//!
//! A task is a rule running, with the frames it returns to. The engine
//! resumes the top frame with a reply; the frame yields a verb, which the
//! next step performs. A verb that cannot go on (a read the store cannot
//! answer yet, a tell that waits) leaves the task where it stands.
//!
//! A requirement runs in place too: its question's rule runs on the
//! requirer's task, above the requirer's frames, as a question asked
//! there would, and the requirer goes on once it has answered. Where it
//! cannot go on, its frames and what it opened move to a task of its own
//! (`set_apart`), and the requirer goes on. In place, what it reads and
//! tells is part of the requirer's run, as a question's is; moved out, it
//! records a run of its own, which the requirer's runs wait for.
//!
//! A task with no frame left, a requirement set apart or one made beside
//! its maker, takes its last reply as its answer, in that step (`takes`):
//! its asker is no frame of its own, so it stands at no place after its
//! ask, which is its maker's next. Every other task stands at a place of
//! its own: the tasks one step makes beside it stand each at a place under
//! that step's (`Names::child`).
//!
//! An attempt's body is written in its rule, so the task that opens it
//! runs it: when it opens, the frame as it was is kept as the waiter's
//! continuation (Machine.v's `awaiting`), and when the attempt ends, that
//! frame goes on with what the attempt gave.
//!
//! Time: a step is O(1) and the work of its verb; a requirement that
//! moves out costs O(its frames and openings).

use luminus_rules::Runs;
use luminus_rules::{
    Answer, Asked, Asking, Cell, FactRef, FrameRef, Reason, Reply, Rules, ScopeChange, Stage, Step,
    Value as _, ValueId, Verb,
};

use crate::memory::Event;
use crate::names::{Binding, Context};
use crate::spaces::{Fact, Failure, SpaceKind};
use crate::{Machine, SpaceId, TaskId};

/// A frame: a rule running, and the asker it returns to.
pub struct Frame {
    pub rule: FrameRef,
    pub question: Asked,
    pub key: crate::Key,
    pub asker: Context,
    /// Which rules of the question are left to try.
    pub dispatch: Dispatch,
    /// What the run of this frame has depended on and done, where it may
    /// be kept.
    pub recording: Option<crate::memory::RecordingId>,
}

/// The rules that name a frame's question (`rules/DRules.v`, `rule_of`):
/// those left to try, by rank under `Override`, all of them under
/// `Contribution`; whether the one at `at` is running its guard; and what
/// the contributions have given, joined.
/// The rules of a question, in the order they are tried.
pub type Candidates = luminus_structures::Id<Vec<luminus_rules::Candidate>>;

#[derive(Clone, Copy, Debug)]
pub struct Dispatch {
    pub candidates: Candidates,
    pub at: usize,
    pub guarding: bool,
    pub law: luminus_rules::Law,
    pub joined: Option<ValueId>,
}

/// A requirement of a question: its answer must agree with the one
/// required.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Required {
    pub question: Asked,
    pub required: ValueId,
}

/// What a task whose frames have all returned gives its answer to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bottom {
    /// A requirement that waited, moved to a task of its own, with the
    /// run it records from there and the questions open where it was
    /// required, which a conflict of its answer is logged under.
    Requirement {
        required: Required,
        own: Option<crate::memory::RecordingId>,
        under: crate::Open,
    },
    /// A block's question: its verdict.
    Block(Asked),
    /// A round's rule: the round's answer.
    Body(SpaceId),
    /// The equation of two values, asked of the language's rule: a refusal
    /// fails the attempt its space is in (`holes.rs`).
    Equation { first: ValueId, second: ValueId },
    /// A run taken up at a value of a hole's class: it ends where its body
    /// answers, before its frame returns (`reading.rs`).
    TakenUp,
}

/// A bracket the top frame is inside.
pub enum Opening {
    /// A put: the context it changed, to put back.
    Put { saved: Context },
    /// An attempt: its space, the frame as it was when it opened, where the
    /// waiter stands, and which frame opened it.
    Attempt {
        space: SpaceId,
        snapshot: FrameRef,
        waiter: Context,
        around: SpaceId,
        caller: usize,
    },
    /// A question that runs in a round: the round, the question, and the
    /// asker's context to go on in with the round's answer.
    Round {
        space: SpaceId,
        question: Asked,
        asker: Context,
    },
    /// A requirement running in place: the frames below `base` are its
    /// requirer's, which goes on in `requirer` once it has answered.
    Requirement {
        base: usize,
        requirer: Context,
        required: Required,
    },
}

impl Opening {
    /// The opening with the same frames named: a copy shares them until
    /// they are copied.
    pub fn shallow(&self) -> Opening {
        match self {
            Opening::Put { saved } => Opening::Put { saved: *saved },
            Opening::Attempt {
                space,
                snapshot,
                waiter,
                around,
                caller,
            } => Opening::Attempt {
                space: *space,
                snapshot: *snapshot,
                waiter: *waiter,
                around: *around,
                caller: *caller,
            },
            Opening::Round {
                space,
                question,
                asker,
            } => Opening::Round {
                space: *space,
                question: *question,
                asker: *asker,
            },
            Opening::Requirement {
                base,
                requirer,
                required,
            } => Opening::Requirement {
                base: *base,
                requirer: *requirer,
                required: *required,
            },
        }
    }
}

impl State {
    pub fn shallow(&self) -> State {
        match self {
            State::Resume(reply) => State::Resume(*reply),
            State::Perform(verb) => State::Perform(*verb),
            State::Return(answer) => State::Return(*answer),
            State::Waiting(space) => State::Waiting(*space),
        }
    }
}

/// A choice: its stage, and its number, by which its task is kept. The
/// barrier reads its place off its task (`choose`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct ChoiceKey {
    pub stage: Stage,
    pub number: u64,
}

pub enum State {
    /// The top frame takes this reply.
    Resume(Reply),
    /// This verb is performed next.
    Perform(Verb),
    /// The frames have all returned this.
    Return(Answer),
    /// The task waits for the attempt it opened to end.
    Waiting(SpaceId),
}

pub struct Task {
    /// When it was made: a trial removes the tasks made after it opened.
    pub born: u64,
    /// Whether it is on the queue of tasks that may step.
    pub queued: bool,
    /// Where it is a requirement, the runs it belongs to.
    pub belongs_to: Vec<crate::memory::RecordingId>,
    /// The spaces it is counted as active in, each with when it was made,
    /// and what it was counted for: its space and what it waited on.
    pub counted: Vec<(SpaceId, u64)>,
    pub counted_for: Option<(SpaceId, Option<Wait>)>,
    pub frames: Vec<Frame>,
    pub bottom: Bottom,
    pub context: Context,
    pub space: SpaceId,
    pub openings: Vec<Opening>,
    pub state: State,
    /// The holes watched for the next read of whether any is filled.
    pub watching: Vec<Cell>,
}

impl Task {
    /// The task with the same frames named: a copy shares them until they
    /// are copied.
    pub fn shallow(&self) -> Task {
        Task {
            born: self.born,
            queued: false,
            counted: Vec::new(),
            counted_for: None,
            belongs_to: self.belongs_to.clone(),
            frames: self
                .frames
                .iter()
                .map(|frame| Frame {
                    dispatch: frame.dispatch,
                    key: frame.key,
                    recording: frame.recording,
                    rule: frame.rule,
                    question: frame.question,
                    asker: frame.asker,
                })
                .collect(),
            bottom: self.bottom,
            context: self.context,
            space: self.space,
            openings: self.openings.iter().map(Opening::shallow).collect(),
            state: self.state.shallow(),
            watching: self.watching.clone(),
        }
    }

    pub fn asking(verb: Verb, bottom: Bottom, context: Context, space: SpaceId) -> Task {
        Task {
            born: 0,
            queued: false,
            counted: Vec::new(),
            counted_for: None,
            belongs_to: Vec::new(),
            frames: Vec::new(),
            bottom,
            context,
            space,
            openings: Vec::new(),
            state: State::Perform(verb),
            watching: Vec::new(),
        }
    }
}

/// Where a task takes a reply: one place on, as after a step that makes
/// a name, or where it stands, as after a tell or a read (Machine.v
/// `goes_on`, `stays`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum At {
    Next,
    Same,
}

/// Why a task cannot step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wait {
    /// A read or a tell of this fact.
    Fact(Fact),
    /// A block's question has answered, and waits for the rest of its work;
    /// or an answer waits to be back in the group it answers, from a trial
    /// that took it.
    Answering,
    /// The attempt it opened.
    Waiter,
    /// An attempt of a later stage: it waits for its frame to open it as a
    /// trial.
    Opener,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    pub(crate) fn task(&self, id: TaskId) -> &Task {
        self.tasks.get(id).expect("a live task")
    }

    pub(crate) fn task_mut(&mut self, id: TaskId) -> &mut Task {
        self.touch_task(id);
        self.tasks.get_mut(id).expect("a live task")
    }

    /// Why the task cannot step, or `None` where it can (Machine.v
    /// `step_task` giving `None`).
    pub(crate) fn waits(&self, id: TaskId) -> Option<Wait> {
        let task = self.task(id);
        match task.state {
            State::Resume(_) => None,
            State::Waiting(_) => Some(Wait::Waiter),
            // An answer comes from the group it answers: a body or a block's
            // question a trial took waits until it is back there.
            State::Return(_) => match task.bottom {
                Bottom::Block(_)
                    if task.frames.is_empty()
                        && (self.block_busy(id)
                            || self.space(task.space).around != Some(self.root)) =>
                {
                    Some(Wait::Answering)
                }
                Bottom::Body(round) if task.frames.is_empty() && task.space != round => {
                    Some(Wait::Answering)
                }
                _ => None,
            },
            State::Perform(verb) => match verb {
                Verb::Ask(Asking::AtLeast(fact, value)) => {
                    let fact = self.fact_seen(fact);
                    if self.at_least_seen(id, fact, value) {
                        None
                    } else if let Fact::Made(hole) = fact {
                        Some(Wait::Fact(self.hole_waits(task.space, hole, value)[0]))
                    } else {
                        Some(Wait::Fact(fact))
                    }
                }
                Verb::Ask(Asking::Final(fact)) => match self.fact_seen(fact) {
                    Fact::Made(hole) => match self.hole_head(task.space, hole) {
                        Some(_) => None,
                        None => Some(Wait::Fact(self.final_waits(task.space, hole))),
                    },
                    fact => match self.seen(id, fact) {
                        Some(held) if self.is_final(fact, held) => None,
                        _ => Some(Wait::Fact(fact)),
                    },
                },
                Verb::Fill(_, hole, value) | Verb::Decide(_, hole, value) if hole.is_hole() => self
                    .tell_hole_waits(task.space, hole, value)
                    .first()
                    .copied()
                    .map(Wait::Fact),
                Verb::Fill(_, cell, value) | Verb::Decide(_, cell, value) => {
                    self.tell_waits(id, Fact::Made(cell), value).map(Wait::Fact)
                }
                Verb::Tell(fact, value) => {
                    let fact = self.fact_seen(fact.fact());
                    self.tell_waits(id, fact, value).map(Wait::Fact)
                }
                // A read of a decided hole's binding waits until its rule
                // binds it; one of any other hole steps, to its fault.
                Verb::Ask(Asking::Bound(hole))
                    if self.decided(hole.cell())
                        && self.binding_seen(task.space, hole.cell()).is_none() =>
                {
                    Some(Wait::Fact(Fact::Made(hole.cell())))
                }
                // A settled read is answered by the space that settles the
                // hole (`freezing.rs`).
                Verb::Ask(Asking::Settled(_, hole)) => {
                    Some(Wait::Fact(self.final_waits(task.space, hole.cell())))
                }
                // A read of every value of a class waits for the class to
                // hold one, as a final read waits for the head.
                Verb::Ask(Asking::EveryValue(_, hole)) => {
                    match self.hole_head(task.space, hole.cell()) {
                        Some(_) => None,
                        None => Some(Wait::Fact(self.final_waits(task.space, hole.cell()))),
                    }
                }
                Verb::Ask(Asking::AnyFilled) => match self.filled_waits(id) {
                    Some(waits) => waits
                        .first()
                        .copied()
                        .map(Wait::Fact)
                        .or(Some(Wait::Fact(Fact::Unmade(luminus_rules::Value::id(()))))),
                    None => None,
                },
                Verb::Open(..) if task.context.stage > Stage::PROPAGATION => Some(Wait::Opener),
                // A body a trial took answers its attempt only from the
                // attempt: it waits until the trial is kept, or, failed,
                // gives it back as it was (Machine.v `answering`).
                Verb::Close(_) => match task.openings.last() {
                    Some(Opening::Attempt { space, .. }) if *space != task.space => {
                        Some(Wait::Answering)
                    }
                    _ => None,
                },
                _ => None,
            },
        }
    }

    /// A fact as read: a block's fact is known by its block's key, which
    /// is made when the block is conducted.
    pub(crate) fn fact_seen(&self, fact: FactRef) -> Fact {
        match fact {
            FactRef::Owned(luminus_rules::Owned { kind, block, form }) => Fact::Owned {
                kind,
                block: self.block_key_of(block),
                form,
            },
            FactRef::Made(cell) => Fact::Made(cell),
            FactRef::Unmade(value) => Fact::Unmade(value),
        }
    }

    /// What a final read of `fact` answers, where it steps: a hole's head,
    /// or what the store holds of any other fact.
    pub(crate) fn final_seen(&self, id: TaskId, fact: Fact) -> Option<ValueId> {
        match fact {
            Fact::Made(hole) => self.hole_head(self.task(id).space, hole),
            _ => self.seen(id, fact),
        }
    }

    /// Whether a read of `fact` at least `value` steps: a hole's view makes
    /// the two the same term, or what the store holds is at least `value`.
    pub(crate) fn at_least_seen(&self, id: TaskId, fact: Fact, value: ValueId) -> bool {
        match fact {
            Fact::Made(hole) => {
                hole.is_hole()
                    && matches!(
                        self.compare(self.task(id).space, hole, value),
                        crate::holes::Compared::Same
                    )
            }
            _ => self
                .seen(id, fact)
                .is_some_and(|held| self.at_least(fact, value, held)),
        }
    }

    /// What a read of whether any watched hole is filled waits on: the
    /// hole each leads to; none where one has a head (Machine.v `waits_on`,
    /// `AnyFilled`). Watching none, it waits on nothing that can come.
    fn filled_waits(&self, id: TaskId) -> Option<Vec<Fact>> {
        let task = self.task(id);
        let holes = task.watching.iter().copied().filter(|hole| hole.is_hole());
        let mut waits = Vec::new();
        for hole in holes {
            if self.hole_head(task.space, hole).is_some() {
                return None;
            }
            waits.push(self.final_waits(task.space, hole));
        }
        Some(waits)
    }

    /// What a read of `hole` final waits on: the hole it leads to.
    pub(crate) fn final_waits(&self, space: SpaceId, hole: Cell) -> Fact {
        match self.lead_hole(space, hole) {
            crate::holes::Lead::Hole(root) if hole.is_hole() => Fact::Made(root),
            _ => Fact::Made(hole),
        }
    }

    /// The holes a tell of `hole` waits to be made around `space`: the
    /// hole and those `value` names (Machine.v `waits_on`, `Tell`).
    pub(crate) fn tell_hole_waits(&self, space: SpaceId, hole: Cell, value: ValueId) -> Vec<Fact> {
        std::iter::once(hole)
            .chain(self.holes_named(value))
            .map(Fact::Made)
            .filter(|fact| !self.made_around(space, *fact))
            .collect()
    }

    /// Every fact a task that cannot step waits on (Machine.v `waits_on`):
    /// one, but a read of entailment of a hole, which waits on the holes
    /// where the two differ, and a tell of a hole, on those not yet made
    /// around it. Empty where it waits on no fact.
    pub(crate) fn wait_facts(&self, id: TaskId) -> Vec<Fact> {
        let task = self.task(id);
        match (self.waits(id), task.state.shallow()) {
            (Some(Wait::Fact(_)), State::Perform(Verb::Ask(Asking::AtLeast(fact, value)))) => {
                match self.fact_seen(fact) {
                    Fact::Made(hole) => self.hole_waits(task.space, hole, value),
                    fact => vec![fact],
                }
            }
            (
                Some(Wait::Fact(_)),
                State::Perform(Verb::Fill(_, hole, value) | Verb::Decide(_, hole, value)),
            ) if hole.is_hole() => self.tell_hole_waits(task.space, hole, value),
            (
                Some(Wait::Fact(_)),
                State::Perform(Verb::Fill(_, cell, _) | Verb::Decide(_, cell, _)),
            ) => vec![Fact::Made(cell)],
            (Some(Wait::Fact(_)), State::Perform(Verb::Tell(fact, _))) => {
                vec![self.fact_seen(fact.fact())]
            }
            (Some(Wait::Fact(_)), State::Perform(Verb::Ask(Asking::AnyFilled))) => {
                self.filled_waits(id).unwrap_or_default()
            }
            (Some(Wait::Fact(fact)), _) => vec![fact],
            _ => Vec::new(),
        }
    }

    /// Whether anything else of the block runs: another task inside its
    /// space, a space inside it, a choice left in it.
    fn block_busy(&self, id: TaskId) -> bool {
        let space = self.task(id).space;
        self.tasks_within(space)
            .into_iter()
            .any(|other| other != id && !matches!(self.task(other).state, State::Waiting(_)))
            || !self.children_of(space).is_empty()
            || !self.space(space).choices.is_empty()
    }

    /// Where a tell waits, the fact it waits on; `None` where it steps
    /// (it is taken, or it conflicts).
    pub(crate) fn tell_waits(&self, id: TaskId, fact: Fact, value: ValueId) -> Option<Fact> {
        let task = self.task(id);
        let space = task.space;
        if !self.holds_no_hole(fact, value) || self.takes_tell(space, fact) {
            return None;
        }
        let own = match fact {
            Fact::Owned { block, .. } => self.names.outermost(task.context.open) == Some(block),
            Fact::Made(cell) => cell.is_hole(),
            Fact::Unmade(_) | Fact::Posted(_) => false,
        };
        let outside_try = matches!(fact, Fact::Owned { .. }) && self.is_block(self.frame_of(space));
        if !own || outside_try {
            return None;
        }
        if !self.made_around(space, fact) {
            return Some(fact);
        }
        match self.held(space, fact) {
            Some(held) => match self.improve(fact, held, value) {
                None => None,
                Some(joined) => (joined != held).then_some(fact),
            },
            None => Some(fact),
        }
    }

    /// One step of a task that can step.
    pub(crate) fn step(&mut self, id: TaskId) {
        self.touch_task(id);
        let state = std::mem::replace(&mut self.task_mut(id).state, State::Return(Ok(().id())));
        match state {
            State::Resume(reply) => self.resume_top(id, reply),
            State::Return(answer) => self.task_mut(id).state = State::Return(answer),
            State::Perform(verb) => self.perform(id, verb),
            State::Waiting(space) => self.task_mut(id).state = State::Waiting(space),
        }
        if let Some(task) = self.tasks.get(id)
            && let State::Return(answer) = task.state
            && task.frames.is_empty()
            && self.waits(id).is_none()
        {
            self.return_to_bottom(id, answer);
        }
    }

    fn resume_top(&mut self, id: TaskId, reply: Reply) {
        let task = self.task(id);
        if let Some(Opening::Requirement { base, .. }) = task.openings.last()
            && *base == task.frames.len()
        {
            let answer = match reply {
                Reply::Answer(answer) | Reply::Ended(answer) => answer,
                _ => unreachable!("a requirement in place is given an answer"),
            };
            return self.answered_in_place(id, answer);
        }
        let rule = task
            .frames
            .last()
            .expect("a task with no frame takes its reply as its answer")
            .rule;
        let step = self.rules.resume(&mut self.frames, rule, reply, self.world);
        self.stepped(id, step);
    }

    /// The top frame's rule went on as `step`.
    fn stepped(&mut self, id: TaskId, step: Step) {
        match step {
            Step::Yielded(verb) => {
                if luminus_structures::census::census_on() {
                    self.yielders
                        .insert(id, luminus_structures::census::last_rule());
                }
                self.task_mut(id).state = State::Perform(verb)
            }
            Step::Complete(answer) => {
                if let Some(answer) = self.dispatched(id, answer) {
                    self.back_to(id, answer);
                }
            }
        }
    }

    /// The rules that name a question, and the first started: its guard
    /// where it has one. `None` where no rule names it.
    pub(crate) fn first_rule(
        &mut self,
        question: Asked,
        declared: luminus_rules::Declared,
    ) -> Option<(FrameRef, Dispatch)> {
        let law = declared.law;
        let candidates = self.candidates_of(question.question, declared.subject, law);
        let first = *self.candidates[candidates].first()?;
        let frame = self.start_candidate(first, question);
        Some((
            frame,
            Dispatch {
                candidates,
                at: 0,
                guarding: first.guarded,
                law,
                joined: None,
            },
        ))
    }

    /// The rules that name questions of a type about subjects of a kind,
    /// in the order they are tried: found once for each pair, as they
    /// depend on the listing alone.
    fn candidates_of(
        &mut self,
        question: std::any::TypeId,
        subject: Option<std::any::TypeId>,
        law: luminus_rules::Law,
    ) -> Candidates {
        if let Some(found) = self.dispatches.get(&(question, subject)) {
            return *found;
        }
        let mut candidates = Vec::new();
        self.rules.candidates(question, subject, &mut candidates);
        if law == luminus_rules::Law::Override {
            candidates.sort_by_key(|candidate| std::cmp::Reverse(candidate.rank));
        }
        let found = self.candidates.push(candidates);
        self.dispatches.insert((question, subject), found);
        found
    }

    fn start_candidate(
        &mut self,
        candidate: luminus_rules::Candidate,
        question: Asked,
    ) -> FrameRef {
        if candidate.guarded {
            self.rules
                .start_guard(&mut self.frames, candidate.rule, question)
        } else {
            self.rules.start(&mut self.frames, candidate.rule, question)
        }
    }

    /// The top frame's rule or guard returned `answer`: the question's
    /// answer, or `None` where another rule of it was started in the frame.
    fn dispatched(&mut self, id: TaskId, answer: Answer) -> Option<Answer> {
        let frame = self.task(id).frames.last().expect("a frame returned");
        let (question, mut dispatch, old) = (frame.question, frame.dispatch, frame.rule);
        let candidate = self.candidates[dispatch.candidates][dispatch.at];
        if dispatch.guarding {
            match answer {
                Ok(applies) if <bool as luminus_rules::Value>::of(applies) => {
                    dispatch.guarding = false;
                    let body = self.rules.start(&mut self.frames, candidate.rule, question);
                    return self.restart_frame(id, old, body, dispatch);
                }
                Ok(_) => {}
                // A guard that is refused refuses the question.
                Err(refusal) => return Some(Err(refusal)),
            }
        } else {
            match (dispatch.law, answer) {
                (luminus_rules::Law::Override, answer) => return Some(answer),
                (luminus_rules::Law::Contribution, Err(refusal)) => return Some(Err(refusal)),
                (luminus_rules::Law::Contribution, Ok(given)) => {
                    dispatch.joined = match dispatch.joined {
                        None => Some(given),
                        Some(joined) => match self.rules.join(question, joined, given) {
                            Some(joined) => Some(joined),
                            None => return Some(Self::refused(Reason::NotAdmitted)),
                        },
                    };
                }
            }
        }
        dispatch.at += 1;
        let Some(next) = self.candidates[dispatch.candidates]
            .get(dispatch.at)
            .copied()
        else {
            return Some(match dispatch.joined {
                Some(joined) => Ok(joined),
                None => Self::refused(Reason::NoEntry),
            });
        };
        dispatch.guarding = next.guarded;
        let started = self.start_candidate(next, question);
        self.restart_frame(id, old, started, dispatch)
    }

    /// The frame runs another rule of its question, from its first step.
    fn restart_frame(
        &mut self,
        id: TaskId,
        old: FrameRef,
        started: FrameRef,
        dispatch: Dispatch,
    ) -> Option<Answer> {
        self.rules.remove(&mut self.frames, old);
        let task = self.task_mut(id);
        let frame = task.frames.last_mut().expect("a frame runs");
        frame.rule = started;
        frame.dispatch = dispatch;
        task.state = State::Resume(Reply::Start);
        None
    }

    /// The top frame returned `answer` to its asker (Machine.v `back_to`,
    /// `Back`), which reads it as its question passes it. A round's rule
    /// returns to its round as it answered: its asker reads it when the
    /// round ends.
    ///
    /// A requirement in place gives its answer to its requirer, which goes
    /// on where it was put when the requirement was asked; any other task
    /// goes on as `takes` says.
    fn back_to(&mut self, id: TaskId, answer: Answer) {
        let frame = self.task_mut(id).frames.pop().expect("a frame returned");
        self.rules.remove(&mut self.frames, frame.rule);
        let task = self.task(id);
        if task.frames.is_empty()
            && matches!(task.bottom, Bottom::Body(_) | Bottom::Equation { .. })
        {
            self.task_mut(id).state = State::Return(answer);
            return;
        }
        if !self.is_action(frame.question) {
            self.remember(id, frame.key, frame.recording, answer);
        }
        let passed = self.passed(frame.question, answer);
        let task = self.task(id);
        if let Some(Opening::Requirement { base, .. }) = task.openings.last()
            && *base == task.frames.len()
        {
            return self.answered_in_place(id, passed);
        }
        self.takes(id, frame.asker, Reply::Answer(passed), At::Next);
    }

    /// Whether `question` is an action, which keeps no answer.
    pub(crate) fn is_action(&self, question: Asked) -> bool {
        self.rules
            .declared(question)
            .is_some_and(|declared| declared.action)
    }

    /// An answer as its question passes it.
    pub(crate) fn passed(&self, question: Asked, answer: Answer) -> Answer {
        match answer {
            Ok(value) if !self.rules.admits(question, value) => Self::refused(Reason::NotAdmitted),
            other => other,
        }
    }

    /// A requirement running in place answered: its requirer goes on, and
    /// the answer is checked. What its run did is part of the run its
    /// requirer is in, as a question's run asked there is.
    fn answered_in_place(&mut self, id: TaskId, answer: Answer) {
        let task = self.task_mut(id);
        let Some(Opening::Requirement {
            requirer, required, ..
        }) = task.openings.pop()
        else {
            unreachable!("a requirement of a question in place answers")
        };
        task.context = requirer;
        task.state = State::Resume(Reply::Done);
        let (space, under) = (task.space, task.context.open);
        self.requirement_holds(space, required, answer, under);
    }

    /// A requirement answered, in `space`, required with the questions
    /// `under` open: true where the answer agrees with the one required;
    /// where it does not, a conflict.
    fn requirement_holds(
        &mut self,
        space: SpaceId,
        required: Required,
        answer: Answer,
        under: crate::Open,
    ) -> bool {
        let Required {
            question,
            required: told,
            ..
        } = required;
        let agrees = match answer {
            Ok(given) => self.rules.join(question, given, told) == Some(given),
            Err(_) => false,
        };
        if !agrees {
            self.conflict(
                space,
                Failure::Unmet {
                    question,
                    required: told,
                    given: answer,
                },
                under,
            );
        }
        agrees
    }

    /// A requirement running in place on the task, which cannot go on,
    /// moves to a task of its own with its frames and what it opened; the
    /// requirer goes on. A computation's moves with a copy of the frame
    /// that holds it, and the requirer goes on from that frame. False where
    /// none runs in place.
    pub(crate) fn set_apart(&mut self, id: TaskId) -> bool {
        let Some(at) = self
            .task(id)
            .openings
            .iter()
            .rposition(|opening| matches!(opening, Opening::Requirement { .. }))
        else {
            return false;
        };
        let task = self.task_mut(id);
        let mut openings: Vec<Opening> = task.openings.drain(at..).collect();
        let Opening::Requirement {
            base,
            requirer,
            required,
        } = openings.remove(0)
        else {
            unreachable!("the opening found is a requirement")
        };
        let frames = task.frames.split_off(base);
        // The frames an attempt opened from are counted from the
        // requirement's first.
        for opening in &mut openings {
            if let Opening::Attempt { caller, .. } = opening {
                *caller -= base;
            }
        }
        // The requirer goes on past it.
        let state = std::mem::replace(&mut task.state, State::Resume(Reply::Done));
        // What the state reads of the holes watched goes with it.
        let watching = std::mem::take(&mut task.watching);
        let (context, space) = (task.context, task.space);
        task.context = requirer;
        // The requirer stands where the first attempt the requirement
        // opened stands, or where the requirement does.
        task.space = openings
            .iter()
            .find_map(|opening| match opening {
                Opening::Attempt { around, .. } => Some(*around),
                _ => None,
            })
            .unwrap_or(space);
        let waited_for: Vec<SpaceId> = openings
            .iter()
            .filter_map(|opening| match opening {
                Opening::Attempt { space, .. } | Opening::Round { space, .. } => Some(*space),
                _ => None,
            })
            .collect();
        // From here it records its run, and the requirer's runs wait for
        // it to pass; an action records none, and the requirer's runs
        // record that it was posted.
        let action = self.is_action(required.question);
        let belongs_to = if action {
            Vec::new()
        } else {
            self.requirement_runs(id)
        };
        let own = (!action).then(|| self.start_recording(space));
        let bottom = Bottom::Requirement {
            required,
            own,
            under: requirer.open,
        };
        let moved = self.add_task(Task {
            born: 0,
            queued: false,
            counted: Vec::new(),
            counted_for: None,
            belongs_to,
            frames,
            bottom,
            context,
            space,
            openings,
            state,
            watching,
        });
        for waited in waited_for {
            self.space_mut(waited).waiter = Some(moved);
        }
        self.ready(moved);
        true
    }

    /// The frames have all returned: to a requirement, to a block, or to a
    /// round.
    fn return_to_bottom(&mut self, id: TaskId, answer: Answer) {
        match self.task(id).bottom {
            Bottom::Requirement {
                required,
                own,
                under,
            } => {
                let space = self.task(id).space;
                let belongs_to = std::mem::take(&mut self.task_mut(id).belongs_to);
                self.remove_task(id);
                if self.requirement_holds(space, required, answer, under) {
                    self.requirement_passed(own, &belongs_to);
                }
            }
            Bottom::Block(block) => {
                let space = self.task(id).space;
                self.remove_task(id);
                self.verdicts.push((block, answer));
                self.wake_block(self.block_key_of(block));
                self.keep(space, ().id());
            }
            Bottom::Equation { first, second } => self.equation_ended(id, first, second, answer),
            Bottom::TakenUp => unreachable!("a run taken up ends where its body answers"),
            Bottom::Body(round) => {
                let place = self.task(id).context.place;
                self.remove_task(id);
                let space = self.space_mut(round);
                space.answer = Some(answer);
                space.ended_at = place;
                // A round whose answer moves nothing is kept as it answers.
                if let Ok(value) = answer
                    && self.round_kept(round)
                {
                    self.keep(round, value);
                }
            }
        }
    }

    /// A round whose answer, joined with what it assumes, is what it
    /// assumes.
    pub(crate) fn round_kept(&self, round: SpaceId) -> bool {
        let space = self.space(round);
        match (space.kind, space.answer) {
            (
                SpaceKind::Round {
                    question, assumed, ..
                },
                Some(Ok(value)),
            ) => self.rules.join(question, assumed, value) == Some(assumed),
            _ => false,
        }
    }

    /// A round whose answer throws its work away: a refusal, or an answer
    /// that moves what it assumes.
    pub(crate) fn throws(&self, round: SpaceId) -> bool {
        let space = self.space(round);
        match (space.kind, space.answer) {
            (
                SpaceKind::Round {
                    question, assumed, ..
                },
                Some(Ok(value)),
            ) => self.rules.join(question, assumed, value) != Some(assumed),
            (SpaceKind::Round { .. }, Some(Err(_))) => true,
            _ => false,
        }
    }

    /// A task made: it is listed in its space.
    pub(crate) fn add_task(&mut self, mut task: Task) -> TaskId {
        self.tasks_born += 1;
        task.born = self.tasks_born;
        self.tasks.insert(task)
    }

    pub(crate) fn remove_task(&mut self, id: TaskId) {
        self.touch_task(id);
        self.uncount(id);
        self.unqueue(id);
        let task = self.tasks.remove(id).expect("a live task");
        self.wake_answering();
        for frame in task.frames {
            self.rules.remove(&mut self.frames, frame.rule);
        }
        for opening in task.openings {
            if let Opening::Attempt { snapshot, .. } = opening {
                self.rules.remove(&mut self.frames, snapshot);
            }
        }
    }

    pub(crate) fn goes_on_with(&mut self, id: TaskId, reply: Reply) {
        self.goes_on(id, reply);
    }

    fn goes_on(&mut self, id: TaskId, reply: Reply) {
        self.takes(id, self.task(id).context, reply, At::Next);
    }

    fn stays(&mut self, id: TaskId, reply: Reply) {
        self.takes(id, self.task(id).context, reply, At::Same);
    }

    /// The task takes `reply` in the context `asker`, at its place or one
    /// step on: its top frame takes it there. A task with no frame, one
    /// that only asks its question, takes the reply as its answer: it goes
    /// to its bottom in this step, and stands at no place again. Its asker
    /// is no frame of its own, and the place after its ask is its maker's
    /// next, where a requirement set apart and its requirer, which goes on
    /// past it, tied in the order of the source. This is the one place a
    /// task takes a reply.
    pub(crate) fn takes(&mut self, id: TaskId, asker: Context, reply: Reply, at: At) {
        if self.task(id).frames.is_empty() {
            let answer = match reply {
                Reply::Answer(answer) | Reply::Ended(answer) => answer,
                _ => unreachable!("a task with no frame is given an answer"),
            };
            self.task_mut(id).state = State::Return(answer);
            return;
        }
        let place = match at {
            At::Next => self.names.advance(asker.place),
            At::Same => asker.place,
        };
        let task = self.task_mut(id);
        task.context = Context { place, ..asker };
        task.state = State::Resume(reply);
    }

    fn perform(&mut self, id: TaskId, verb: Verb) {
        match verb {
            Verb::Ask(asking) => self.ask(id, asking),
            Verb::Tell(fact, value) => self.tell(id, fact.fact(), value),
            Verb::Fill(_, hole, value) => self.tell(id, FactRef::Made(hole), value),
            Verb::Decide(_, hole, value) => {
                let (space, open) = (self.task(id).space, self.task(id).context.open);
                let teller = crate::holes::Teller { open: Some(open) };
                self.decided_by_its_rule(space, hole, value, teller);
                self.stays(id, Reply::Done);
            }
            Verb::Require {
                question,
                uses,
                answer,
            } => self.require(id, question, uses, answer),
            Verb::Post { action, uses } => self.post(id, action, uses),
            Verb::Watch(hole) => {
                self.task_mut(id).watching.push(hole.cell());
                self.stays(id, Reply::Done);
            }
            Verb::Enter(change) => self.enter(id, change),
            Verb::Leave => {
                let Some(Opening::Put { saved }) = self.task_mut(id).openings.pop() else {
                    unreachable!("a put's body leaves the put it entered")
                };
                let task = self.task_mut(id);
                task.context = Context {
                    place: task.context.place,
                    ..saved
                };
                task.state = State::Resume(Reply::Done);
            }
            Verb::Open(_, order) => self.open(id, order),
            Verb::Close(answer) => self.close(id, answer),
            Verb::TakenUp(answer) => self.taken_up_ended(id, answer),
        }
    }

    /// The answer `question` must have, required by the task: in place,
    /// as a question asked there would run; an action of a later stage is a
    /// choice of the task's space.
    fn require(&mut self, id: TaskId, question: Asked, uses: luminus_rules::Uses, answer: ValueId) {
        let task = self.task(id);
        let (context, space) = (task.context, task.space);
        let stage = self
            .rules
            .declared(question)
            .map_or(Stage::PROPAGATION, |declared| declared.stage);
        let ask = Verb::Ask(Asking::Ruled(question, uses));
        let required = Required {
            question,
            required: answer,
        };
        if stage > Stage::PROPAGATION {
            let checking = Task::asking(
                ask,
                Bottom::Requirement {
                    required,
                    own: None,
                    under: context.open,
                },
                Context {
                    place: self.choice_place(space, question, uses, context),
                    ..context
                },
                space,
            );
            self.add_choice(space, stage, checking);
            return self.goes_on(id, Reply::Done);
        }
        let requirer = Context {
            place: self.names.advance(context.place),
            ..context
        };
        let task = self.task_mut(id);
        let base = task.frames.len();
        task.openings.push(Opening::Requirement {
            base,
            requirer,
            required,
        });
        task.state = State::Perform(ask);
        // An order drawn may take the requirer's next step first, as where
        // the requirement had waited; else the question is asked in this
        // step. In an attempt in the order of the source the earliest task
        // steps, so a requirement runs as a task of its own, at its place.
        if self.stands_in_order(space) || self.draw(2) == Some(1) {
            self.set_apart(id);
        } else {
            self.ask(id, Asking::Ruled(question, uses));
        }
    }

    /// An action posted by the task, on the view `uses` names (Machine.v
    /// `step_task`, a check of an action): where its key is posted in the
    /// task's space or a space around, it runs no more; else it is listed
    /// in the space, a fact of its layer, and required as a question is.
    /// The run that posts it records it, so a record taken again posts it
    /// again (`memory.rs`).
    fn post(&mut self, id: TaskId, action: Asked, uses: luminus_rules::Uses) {
        self.note(id, Event::Posted(action, uses));
        let space = self.task(id).space;
        if self.posted_from(id, space, action, uses) {
            self.require(id, action, uses, ().id());
        } else {
            self.goes_on(id, Reply::Done);
        }
    }

    /// An action a record posted, posted again where the record is taken
    /// (`memory.rs`): listed in the task's space where it is not posted
    /// around, and required by a task of its own, or a choice of its
    /// stage, since the task that takes the record goes on with its
    /// answer. The `nth` action the record posts stands at the `nth` place
    /// under the ask, where the question's rule would have run: each at a
    /// place of its own, before the taker's next step.
    pub(crate) fn posted_again(
        &mut self,
        id: TaskId,
        (action, uses): (Asked, luminus_rules::Uses),
        nth: u32,
    ) {
        let (context, space) = (self.task(id).context, self.task(id).space);
        if !self.posted_from(id, space, action, uses) {
            return;
        }
        let stage = self
            .rules
            .declared(action)
            .map_or(Stage::PROPAGATION, |declared| declared.stage);
        let required = Required {
            question: action,
            required: ().id(),
        };
        let requiring = Task::asking(
            Verb::Ask(Asking::Ruled(action, uses)),
            Bottom::Requirement {
                required,
                own: None,
                under: context.open,
            },
            Context {
                place: if stage > Stage::PROPAGATION {
                    self.choice_place(space, action, uses, context)
                } else {
                    self.names.child(context.place, nth)
                },
                ..context
            },
            space,
        );
        if stage > Stage::PROPAGATION {
            self.add_choice(space, stage, requiring);
        } else {
            let requiring = self.add_task(requiring);
            self.ready(requiring);
        }
    }

    /// Where a choice of `question`, on the view `uses` names from the scope
    /// of `context`, stands in `space`: an action's, where its run is
    /// placed (Machine.v `run_at`); any other, where it was made.
    fn choice_place(
        &mut self,
        space: SpaceId,
        question: Asked,
        uses: luminus_rules::Uses,
        context: Context,
    ) -> crate::Place {
        let action = self
            .rules
            .declared(question)
            .is_some_and(|declared| declared.action);
        match self.names.view_of(context.scope, uses.levels()) {
            Some(view) if action => {
                let key = self.names.key(question, view);
                self.names.run_place(self.space(space).name, key)
            }
            _ => context.place,
        }
    }

    /// `action`, on the view `uses` names from the task's scope, listed in
    /// `space`: false where it is posted there or in a space around
    /// already.
    pub(crate) fn posted_from(
        &mut self,
        id: TaskId,
        space: SpaceId,
        action: Asked,
        uses: luminus_rules::Uses,
    ) -> bool {
        let scope = self.task(id).context.scope;
        let view = self.names.view_of(scope, uses.levels()).unwrap_or(None);
        let run = self.names.key(action, view);
        let posted = Fact::Posted(run);
        if self.innermost_holder(space, posted).is_some() {
            return false;
        }
        self.space_mut(space).layer.set(posted, ().id());
        self.holders.entry(posted).or_default().push(space);
        true
    }

    fn ask(&mut self, id: TaskId, asking: Asking) {
        let context = self.task(id).context;
        match asking {
            Asking::AtLeast(fact, value) => {
                let fact = self.fact_seen(fact);
                self.note(id, Event::AtLeast(fact, value));
                self.stays(id, Reply::Done);
            }
            Asking::Final(fact) => {
                let fact = self.fact_seen(fact);
                let held = self
                    .final_seen(id, fact)
                    .expect("a final read steps where the fact is held");
                if let Fact::Made(hole) = fact
                    && hole.is_hole()
                    && luminus_structures::census::census_on()
                {
                    let root = self.root_hole(self.task(id).space, hole);
                    luminus_structures::census::read(
                        "lead",
                        luminus_structures::census::Saw::Lead(root.index() as u64),
                        Some(self.yielder(id)),
                    );
                }
                self.note(id, Event::Final(fact, held));
                self.stays(id, Reply::Answer(Ok(held)));
            }
            Asking::Bound(hole) => {
                let space = self.task(id).space;
                let hole = hole.cell();
                let Some(bound) = self
                    .binding_seen(space, hole)
                    .filter(|_| self.decided(hole))
                else {
                    if self.fault.is_none() {
                        self.fault = Some(crate::Fault::NotDecided {
                            hole,
                            read_in: self.space(space).name,
                        });
                    }
                    return;
                };
                self.note(id, Event::Bound(hole, bound));
                self.stays(id, Reply::Answer(Ok(bound)));
            }
            Asking::Ruled(question, uses) => {
                let stage = self
                    .rules
                    .declared(question)
                    .map_or(Stage::PROPAGATION, |declared| declared.stage);
                let checking = matches!(self.task(id).bottom, Bottom::Requirement { required, .. } if required.question == question)
                    && self.task(id).frames.is_empty();
                if stage > Stage::PROPAGATION && !checking {
                    self.goes_on(id, Reply::Answer(Self::refused(Reason::LaterStage)));
                } else {
                    self.enter_rule(id, question, uses);
                }
            }
            Asking::Depth => {
                let depth = self.names.depth(context.scope) as u64;
                self.stays(id, Reply::Answer(Ok(depth.id())));
            }
            Asking::TypeAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.kind)
                    .ok_or(luminus_rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Answer(reading));
            }
            Asking::ValueAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.value)
                    .ok_or(luminus_rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Read(reading));
            }
            Asking::KnownAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.known)
                    .ok_or(luminus_rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Read(reading));
            }
            Asking::InForce(slot) => {
                let reading = self.names.in_force(context.forces, slot).flatten();
                self.note(id, Event::Force(slot, reading));
                self.stays(id, Reply::Read(Ok(reading)));
            }
            Asking::Settled(..) => unreachable!("a settled read waits for its space to answer it"),
            // A hole as it is: the value it leads to now, or none (Machine.v
            // `AsItIs`). Only an action reads it, and an action's run is no
            // record.
            Asking::AsItIs(_, hole) => {
                let read = match self.lead_hole(self.task(id).space, hole.cell()) {
                    crate::holes::Lead::Term(value) => Some(value),
                    crate::holes::Lead::Hole(_) => None,
                };
                if luminus_structures::census::census_on() {
                    let root = self.root_hole(self.task(id).space, hole.cell());
                    luminus_structures::census::read(
                        "as it is",
                        match read {
                            Some(_) => luminus_structures::census::Saw::Value,
                            None => luminus_structures::census::Saw::Hole(root.index() as u64),
                        },
                        Some(self.yielder(id)),
                    );
                }
                self.stays(id, Reply::Read(Ok(read)));
            }
            // Holes as they are: each watched hole read as `AsItIs` reads
            // one, in this one step.
            Asking::AsTheyAre(_) => {
                let space = self.task(id).space;
                let mut mask = 0u64;
                for (index, &hole) in self.task(id).watching.iter().enumerate() {
                    let led = matches!(self.lead_hole(space, hole), crate::holes::Lead::Term(_));
                    if led {
                        mask |= 1 << index;
                    }
                    if luminus_structures::census::census_on() {
                        let root = self.root_hole(space, hole);
                        luminus_structures::census::read(
                            "as they are",
                            match led {
                                true => luminus_structures::census::Saw::Value,
                                false => luminus_structures::census::Saw::Hole(root.index() as u64),
                            },
                            Some(self.yielder(id)),
                        );
                    }
                }
                self.task_mut(id).watching.clear();
                self.stays(id, Reply::Read(Ok(Some(luminus_rules::Value::id(mask)))));
            }
            Asking::EveryValue(_, hole) => self.read_every_value(id, hole.cell()),
            Asking::AnyFilled => {
                self.task_mut(id).watching.clear();
                self.stays(id, Reply::Done);
            }
            Asking::NewHole(_, description) => {
                let cell = self.names.described(context.open, description);
                self.made_in(self.task(id).space, cell, context.place);
                self.goes_on(id, Reply::Answer(Ok(luminus_rules::Value::id(cell))));
            }
            Asking::NewHoleHere(_, description) => {
                let cell =
                    self.names
                        .hole_here(context.open, context.place, context.run, description);
                self.made_in(self.task(id).space, cell, context.place);
                self.goes_on(id, Reply::Answer(Ok(luminus_rules::Value::id(cell))));
            }
            Asking::NewName => {
                let cell = self.names.name(context.open, context.place);
                self.goes_on(id, Reply::Answer(Ok(luminus_rules::Value::id(cell))));
            }
            Asking::Description(hole) => {
                let read = self.names.description(hole);
                self.stays(id, Reply::Read(Ok(Some(read))));
            }
        }
    }

    /// The task enters a question's rule, on its view, at its stage, with
    /// the asker's context to return to; or is answered at once (Machine.v
    /// `enter_rule`). A question that assumes something of itself runs its
    /// rule in a round: a space of its own, named by where the rule starts,
    /// with a task of its own; the asker waits for the round.
    fn enter_rule(&mut self, id: TaskId, question: Asked, uses: luminus_rules::Uses) {
        let context = self.task(id).context;
        let Some(view) = self.names.view_of(context.scope, uses.levels()) else {
            return self.goes_on(id, Reply::Answer(Self::refused(Reason::NoEntry)));
        };
        let key = self.names.key(question, view);
        let assumed = self.names.assumed(context.open, key);
        self.note(id, Event::Open(key, assumed));
        match assumed {
            Some(Some(assumed)) => {
                self.counts.answered_at_once += 1;
                return self.goes_on(id, Reply::Answer(Ok(assumed)));
            }
            Some(None) => {
                self.counts.answered_at_once += 1;
                return self.goes_on(id, Reply::Answer(Self::refused(Reason::AsksItself)));
            }
            None => {}
        }
        let declared = self.rules.declared(question);
        let stage = declared.map_or(Stage::PROPAGATION, |declared| declared.stage);
        let place = self.names.enter(context.place);
        if let Some(assumed) = declared.and_then(|declared| declared.assumption) {
            self.note(id, Event::Unkept);
            let start = crate::spaces::Start {
                scope: view,
                forces: context.forces,
                around: context.open,
                place,
                stage,
                run: context.run,
            };
            let around = self.task(id).space;
            let round = self.add_space(
                place,
                around,
                SpaceKind::Round {
                    question,
                    key,
                    assumed,
                    start,
                },
            );
            self.space_mut(round).waiter = Some(id);
            self.counts.rounds += 1;
            let task = self.task_mut(id);
            task.openings.push(Opening::Round {
                space: round,
                question,
                asker: context,
            });
            task.state = State::Waiting(round);
            self.start_round(round);
            return;
        }
        // An action keeps no answer: its run is no record, and records
        // nothing of its poster's.
        let action = declared.is_some_and(|declared| declared.action);
        if !action && self.take(id, question, key) {
            return;
        }
        let Some((rule, dispatch)) =
            declared.and_then(|declared| self.first_rule(question, declared))
        else {
            return self.goes_on(id, Reply::Answer(Self::refused(Reason::NoEntry)));
        };
        self.counts.rules_run += 1;
        let open = self.names.open(context.open, key, None);
        // A block's question runs its try, a space of its own, and is asked
        // once, by the conductor: its run is no record.
        let block =
            matches!(self.task(id).bottom, Bottom::Block(_)) && self.task(id).frames.is_empty();
        let space = self.task(id).space;
        let recording = (!action && !block).then(|| self.start_recording(space));
        // An action's rule runs as a run of its own, which names the holes
        // made in it: the action, and the steps of its place inside it. It
        // stands where its value is placed, under the name of the space it
        // runs in, whoever posted it (Machine.v `run_at`).
        let (place, run) = if action {
            let base = self.names.run_place(self.space(space).name, key);
            let run = crate::Run {
                action: key,
                outside: self.names.depth_of_place(base),
            };
            (self.names.enter(base), Some(run))
        } else {
            (place, context.run)
        };
        let task = self.task_mut(id);
        task.frames.push(Frame {
            rule,
            question,
            key,
            asker: context,
            dispatch,
            recording,
        });
        task.context = Context {
            scope: view,
            forces: context.forces,
            open,
            place,
            stage,
            run,
        };
        task.state = State::Resume(Reply::Start);
    }

    /// A round's rule starts, in its round, from what the round assumes.
    pub(crate) fn start_round(&mut self, round: SpaceId) {
        let SpaceKind::Round {
            question,
            key,
            assumed,
            start,
        } = self.space(round).kind
        else {
            unreachable!("a round starts its rule")
        };
        let declared = self
            .rules
            .declared(question)
            .expect("a question that runs in a round is declared");
        let (rule, dispatch) = self
            .first_rule(question, declared)
            .expect("a question that runs in a round has a rule");
        let open = self.names.open(start.around, key, Some(assumed));
        let context = Context {
            scope: start.scope,
            forces: start.forces,
            open,
            place: start.place,
            stage: start.stage,
            run: start.run,
        };
        let mut task = Task::asking(Verb::Leave, Bottom::Body(round), context, round);
        task.frames.push(Frame {
            rule,
            question,
            key,
            asker: context,
            dispatch,
            recording: None,
        });
        task.state = State::Resume(Reply::Start);
        let task = self.add_task(task);
        self.ready(task);
    }

    fn tell(&mut self, id: TaskId, fact: FactRef, value: ValueId) {
        let fact = self.fact_seen(fact);
        if self.tell_fact(id, fact, value) {
            self.note(id, Event::Tell(fact, value));
            self.stays(id, Reply::Done);
        }
    }

    /// A tell that steps (Machine.v `step_task`, `Tell`): true where it is
    /// taken, false where it conflicted and the task's attempt failed.
    pub(crate) fn tell_fact(&mut self, id: TaskId, fact: Fact, value: ValueId) -> bool {
        let space = self.task(id).space;
        // A tell of a hole is an equation, told in the teller's space
        // (`holes.rs`); a name is never told, and conflicts below.
        if let Fact::Made(hole) = fact
            && hole.is_hole()
        {
            let context = self.task(id).context;
            let teller = crate::holes::Teller {
                open: Some(context.open),
            };
            self.equated(space, hole, value, teller);
            return true;
        }
        if !self.holds_no_hole(fact, value) {
            self.conflict(
                space,
                Failure::Conflict(fact, value),
                self.task(id).context.open,
            );
            return false;
        }
        if self.takes_tell(space, fact) {
            if self.told_in(space, fact, value) {
                return true;
            }
            self.conflict(
                space,
                Failure::Conflict(fact, value),
                self.task(id).context.open,
            );
            return false;
        }
        // Not taken here: another block's fact, or the block's own outside
        // every attempt, fails; a hole made around the frame, or the block's
        // own in any other attempt, is asked, and steps only where the fact
        // holds the value already.
        match self
            .held(space, fact)
            .and_then(|held| self.improve(fact, held, value).map(|joined| (held, joined)))
        {
            Some((held, joined)) if joined == held && self.tell_conflicts(id, fact).is_none() => {
                true
            }
            _ => {
                self.conflict(
                    space,
                    Failure::Conflict(fact, value),
                    self.task(id).context.open,
                );
                false
            }
        }
    }

    /// Where a tell outside its frame fails whatever the store holds.
    fn tell_conflicts(&self, id: TaskId, fact: Fact) -> Option<()> {
        let task = self.task(id);
        let own = match fact {
            Fact::Owned { block, .. } => self.names.outermost(task.context.open) == Some(block),
            Fact::Made(cell) => cell.is_hole(),
            Fact::Unmade(_) | Fact::Posted(_) => false,
        };
        let outside_try =
            matches!(fact, Fact::Owned { .. }) && self.is_block(self.frame_of(task.space));
        (!own || outside_try).then_some(())
    }

    /// A put, as Design.v enters it (`enter`), on the task's scope and
    /// contexts; the body runs in the same task.
    fn enter(&mut self, id: TaskId, change: ScopeChange) {
        let saved = self.task(id).context;
        let mut context = saved;
        match change {
            ScopeChange::Bind(kind) => {
                context.scope = self.names.bind(
                    context.scope,
                    Binding {
                        kind,
                        value: None,
                        known: None,
                    },
                )
            }
            ScopeChange::Define(kind, value) => {
                context.scope = self.names.bind(
                    context.scope,
                    Binding {
                        kind,
                        value: Some(value),
                        known: None,
                    },
                )
            }
            ScopeChange::Refine(level, known) => {
                let mut bindings = self.names.bindings(context.scope);
                match bindings.get_mut(level as usize) {
                    Some(binding) if binding.known.is_none() => binding.known = Some(known),
                    _ => {
                        return self.goes_on(id, Reply::Ended(Self::refused(Reason::AlreadyKnown)));
                    }
                }
                context.scope = self.names.scope_of(&bindings);
            }
            ScopeChange::Enforce(slot, value) => {
                context.forces = self.names.force(context.forces, slot, value)
            }
        }
        let task = self.task_mut(id);
        task.openings.push(Opening::Put { saved });
        task.context = context;
        task.state = State::Resume(Reply::Run);
    }

    /// An attempt of the task opens a space: its body runs in it, at the
    /// next place, and the task as it was waits for it (Machine.v
    /// `attempted`). An attempt of a later stage never steps here: it waits
    /// as an opener (`waits`), and its frame opens it as a trial
    /// (`choosing.rs`, `open_trial`).
    fn open(&mut self, id: TaskId, order: luminus_rules::Order) {
        let task = self.task(id);
        let (context, around) = (task.context, task.space);
        let try_ = self.is_block(self.frame_of(around))
            && self.names.open_count(context.open) == 1
            && self.names.here(context.place) == 0;
        let name = self.names.advance(context.place);
        let kind = if try_ {
            SpaceKind::Try(
                self.names
                    .outermost(context.open)
                    .expect("a block's rule has its question open"),
            )
        } else {
            SpaceKind::Attempt
        };
        let space = self.add_space(name, around, kind);
        self.index_space(space);
        self.opened_in(space, order);
        let caller = self.task(id).frames.len() - 1;
        let live = self.task(id).frames[caller].rule;
        let snapshot = self.rules.copy(&mut self.frames, live);
        let waiter_place = self.names.advance(name);
        self.space_mut(space).waiter = Some(id);
        let task = self.task_mut(id);
        task.openings.push(Opening::Attempt {
            space,
            snapshot,
            waiter: Context {
                place: waiter_place,
                ..context
            },
            around,
            caller,
        });
        task.context.place = name;
        task.space = space;
        task.state = State::Resume(Reply::Run);
    }

    /// The attempt's body answered: its space keeps the answer, and the
    /// task waits for the space to end (Machine.v `back_to`, `MainOf`).
    fn close(&mut self, id: TaskId, answer: Answer) {
        let Some(Opening::Attempt { space, around, .. }) = self.task(id).openings.last() else {
            unreachable!("an attempt's body closes the attempt it opened")
        };
        let (space, around) = (*space, *around);
        let place = self.task(id).context.place;
        let opened = self.space_mut(space);
        opened.answer = Some(answer);
        opened.ended_at = place;
        let task = self.task_mut(id);
        task.space = around;
        task.state = State::Waiting(space);
    }
}
