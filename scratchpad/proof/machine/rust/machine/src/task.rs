//! The step of a task (Machine.v "the step of a task").
//!
//! A task is a rule running, with the frames it returns to. The engine
//! resumes the top frame with a reply; the frame yields a verb, which the
//! next step performs. A verb that cannot go on (a read the store cannot
//! answer yet, a tell that waits) leaves the task where it stands.
//!
//! An attempt's body is written in its rule, so the task that opens it
//! runs it: when it opens, the frame as it was is kept as the waiter's
//! continuation (Machine.v's `awaiting`), and when the attempt ends, that
//! frame goes on with what the attempt gave.
//!
//! Time: a step is O(1) and the work of its verb.

use rules::{
    Answer, Asked, Asking, CellKind, FactRef, FrameRef, Reason, Reply, Rules, ScopeChange, Stage,
    Step, ValueId, Verb,
};

use crate::names::{Binding, Context};
use crate::spaces::{Fact, Failure, Space, SpaceKind};
use crate::{Machine, SpaceId, TaskId};

/// A frame: a rule running, and the asker it returns to.
pub struct Frame {
    pub rule: FrameRef,
    pub question: Asked,
    pub asker: Context,
}

/// What a task whose frames have all returned gives its answer to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bottom {
    /// A requirement: the question's answer must agree with this one.
    Requirement { question: Asked, answer: ValueId },
    /// A block's question: its verdict.
    Block(Asked),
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
    /// Whether it is on the queue of tasks that may step.
    pub queued: bool,
    pub frames: Vec<Frame>,
    pub bottom: Bottom,
    pub context: Context,
    pub space: SpaceId,
    pub openings: Vec<Opening>,
    pub state: State,
}

impl Task {
    pub fn asking(verb: Verb, bottom: Bottom, context: Context, space: SpaceId) -> Task {
        Task {
            queued: false,
            frames: Vec::new(),
            bottom,
            context,
            space,
            openings: Vec::new(),
            state: State::Perform(verb),
        }
    }
}

/// Why a task cannot step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wait {
    /// A read or a tell of this fact.
    Fact(Fact),
    /// A block's question has answered, and waits for the rest of its work.
    Answering,
    /// The attempt it opened.
    Waiter,
}

impl<R: Rules> Machine<R> {
    pub(crate) fn task(&self, id: TaskId) -> &Task {
        self.tasks.get(id).expect("a live task")
    }

    pub(crate) fn task_mut(&mut self, id: TaskId) -> &mut Task {
        self.tasks.get_mut(id).expect("a live task")
    }

    /// Why the task cannot step, or `None` where it can (Machine.v
    /// `step_task` giving `None`).
    pub(crate) fn waits(&self, id: TaskId) -> Option<Wait> {
        let task = self.task(id);
        match task.state {
            State::Resume(_) => None,
            State::Waiting(_) => Some(Wait::Waiter),
            State::Return(_) => match task.bottom {
                Bottom::Block(_) if task.frames.is_empty() && self.block_busy(id) => {
                    Some(Wait::Answering)
                }
                _ => None,
            },
            State::Perform(verb) => match verb {
                Verb::Ask(Asking::AtLeast(fact, value)) => {
                    let fact = self.fact_seen(fact);
                    match self.seen(id, fact) {
                        Some(held) if self.at_least(fact, value, held) => None,
                        _ => Some(Wait::Fact(fact)),
                    }
                }
                Verb::Ask(Asking::Final(fact)) => {
                    let fact = self.fact_seen(fact);
                    match self.seen(id, fact) {
                        Some(held) if self.is_final(fact, held) => None,
                        _ => Some(Wait::Fact(fact)),
                    }
                }
                Verb::Tell(fact, value) => self
                    .tell_waits(id, self.fact_seen(fact), value)
                    .map(Wait::Fact),
                _ => None,
            },
        }
    }

    /// A fact as read: a block's fact is known by its block's key, which
    /// is made when the block is conducted.
    fn fact_seen(&self, fact: FactRef) -> Fact {
        match fact {
            FactRef::Owned { kind, block, form } => Fact::Owned {
                kind,
                block: self.block_key_of(block),
                form,
            },
            FactRef::Made(cell) => Fact::Made(cell),
            FactRef::Unmade(value) => Fact::Unmade(value),
        }
    }

    /// Whether anything else of the block runs: another task inside its
    /// space, a space inside it.
    fn block_busy(&self, id: TaskId) -> bool {
        let space = self.task(id).space;
        self.tasks.ids().any(|other| {
            other != id
                && !matches!(self.task(other).state, State::Waiting(_))
                && self.within(self.task(other).space, space)
        }) || self.spaces.ids().any(|inner| self.strictly(inner, space))
    }

    /// Where a tell waits, the fact it waits on; `None` where it steps
    /// (it is taken, or it conflicts).
    fn tell_waits(&self, id: TaskId, fact: Fact, value: ValueId) -> Option<Fact> {
        let task = self.task(id);
        let space = task.space;
        if !self.holds_no_hole(fact, value) || self.made_here(space, fact) {
            return None;
        }
        let own = match fact {
            Fact::Owned { block, .. } => self.names.outermost(task.context.open) == Some(block),
            Fact::Made(cell) => cell.is_hole(),
            Fact::Unmade(_) => false,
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
        let state = std::mem::replace(&mut self.task_mut(id).state, State::Return(Ok(ValueId(0))));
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
        let Some(frame) = self.task(id).frames.last() else {
            let answer = match reply {
                Reply::Answer(answer) | Reply::Ended(answer) => answer,
                _ => unreachable!("a task with no frame is given an answer"),
            };
            self.task_mut(id).state = State::Return(answer);
            return;
        };
        let rule = frame.rule;
        match self.rules.resume(&mut self.frames, rule, reply) {
            Step::Yielded(verb) => self.task_mut(id).state = State::Perform(verb),
            Step::Complete(answer) => self.back_to(id, answer),
        }
    }

    /// The top frame returned `answer` to its asker (Machine.v `back_to`,
    /// `Back`).
    fn back_to(&mut self, id: TaskId, answer: Answer) {
        let frame = self.task_mut(id).frames.pop().expect("a frame returned");
        self.rules.remove(&mut self.frames, frame.rule);
        let passed = match answer {
            Ok(value) if !self.rules.admits(frame.question, value) => {
                Self::refused(Reason::NotAdmitted)
            }
            other => other,
        };
        let place = self.names.advance(frame.asker.place);
        let task = self.task_mut(id);
        task.context = Context {
            place,
            ..frame.asker
        };
        task.state = State::Resume(Reply::Answer(passed));
    }

    /// The frames have all returned: to a requirement, or to a block.
    fn return_to_bottom(&mut self, id: TaskId, answer: Answer) {
        match self.task(id).bottom {
            Bottom::Requirement {
                question,
                answer: told,
            } => {
                let agrees = match answer {
                    Ok(given) => self.rules.join(question, given, told) == Some(given),
                    Err(_) => false,
                };
                let space = self.task(id).space;
                self.remove_task(id);
                if !agrees {
                    self.conflict(space, Failure::Unmet(question, told));
                }
            }
            Bottom::Block(block) => {
                let space = self.task(id).space;
                self.remove_task(id);
                self.verdicts.push((block, answer));
                self.wake_block(self.block_key_of(block));
                self.keep(space, ValueId(0));
            }
        }
    }

    pub(crate) fn remove_task(&mut self, id: TaskId) {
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

    fn goes_on(&mut self, id: TaskId, reply: Reply) {
        let place = self.names.advance(self.task(id).context.place);
        let task = self.task_mut(id);
        task.context.place = place;
        task.state = State::Resume(reply);
    }

    fn stays(&mut self, id: TaskId, reply: Reply) {
        self.task_mut(id).state = State::Resume(reply);
    }

    fn perform(&mut self, id: TaskId, verb: Verb) {
        match verb {
            Verb::Ask(asking) => self.ask(id, asking),
            Verb::Tell(fact, value) => self.tell(id, fact, value),
            Verb::Require {
                question,
                uses,
                answer,
            } => {
                let task = self.task(id);
                let (context, space) = (task.context, task.space);
                let stage = self
                    .rules
                    .declared(question)
                    .map_or(Stage::PROPAGATION, |declared| declared.stage);
                assert_eq!(
                    stage,
                    Stage::PROPAGATION,
                    "a requirement of a later stage is a choice, not built yet"
                );
                let checking = self.tasks.insert(crate::task::Task::asking(
                    Verb::Ask(Asking::Ruled(question, uses)),
                    Bottom::Requirement { question, answer },
                    context,
                    space,
                ));
                self.ready(checking);
                self.goes_on(id, Reply::Done);
            }
            Verb::Enter(change) => self.enter(id, change),
            Verb::Leave(answer) => {
                let Some(Opening::Put { saved }) = self.task_mut(id).openings.pop() else {
                    unreachable!("a put's body leaves the put it entered")
                };
                let task = self.task_mut(id);
                task.context = Context {
                    place: task.context.place,
                    ..saved
                };
                task.state = State::Resume(Reply::Ended(answer));
            }
            Verb::Open => self.open(id),
            Verb::Close(answer) => self.close(id, answer),
        }
    }

    fn ask(&mut self, id: TaskId, asking: Asking) {
        let context = self.task(id).context;
        match asking {
            Asking::AtLeast(..) => self.stays(id, Reply::Done),
            Asking::Final(fact) => {
                let fact = self.fact_seen(fact);
                let held = self
                    .seen(id, fact)
                    .expect("a final read steps where the fact is held");
                self.stays(id, Reply::Answer(Ok(held)));
            }
            Asking::Ruled(question, uses) => {
                let stage = self
                    .rules
                    .declared(question)
                    .map_or(Stage::PROPAGATION, |declared| declared.stage);
                let checking = matches!(self.task(id).bottom, Bottom::Requirement { question: of, .. } if of == question)
                    && self.task(id).frames.is_empty();
                if stage > Stage::PROPAGATION && !checking {
                    self.goes_on(id, Reply::Answer(Self::refused(Reason::LaterStage)));
                } else {
                    self.enter_rule(id, question, uses);
                }
            }
            Asking::Depth => {
                let depth = self.names.depth(context.scope) as u64;
                self.stays(id, Reply::Answer(Ok(ValueId(depth))));
            }
            Asking::TypeAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.kind)
                    .ok_or(rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Answer(reading));
            }
            Asking::ValueAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.value)
                    .ok_or(rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Read(reading));
            }
            Asking::KnownAt(level) => {
                let reading = self
                    .names
                    .binding(context.scope, level)
                    .map(|binding| binding.known)
                    .ok_or(rules::Refusal::Reason(Reason::NoEntry));
                self.stays(id, Reply::Read(reading));
            }
            Asking::InForce(slot) => {
                let reading = self.names.in_force(context.forces, slot).flatten();
                self.stays(id, Reply::Read(Ok(reading)));
            }
            Asking::NewCell(kind) => {
                let cell = self.names.cell(kind, context.open, context.place);
                if kind == CellKind::Hole {
                    let space = self.task(id).space;
                    self.space_mut(space).made.push(cell);
                }
                self.goes_on(id, Reply::Answer(Ok(rules::Value::id(cell))));
            }
        }
    }

    /// The task enters a question's rule, on its view, at its stage, with
    /// the asker's context to return to; or is answered at once (Machine.v
    /// `enter_rule`).
    fn enter_rule(&mut self, id: TaskId, question: Asked, uses: rules::Uses) {
        let context = self.task(id).context;
        let Some(view) = self.names.view_of(context.scope, uses.levels()) else {
            return self.goes_on(id, Reply::Answer(Self::refused(Reason::NoEntry)));
        };
        let key = self.names.key(question, view.clone());
        match self.names.assumed(context.open, key) {
            Some(Some(assumed)) => return self.goes_on(id, Reply::Answer(Ok(assumed))),
            Some(None) => {
                return self.goes_on(id, Reply::Answer(Self::refused(Reason::AsksItself)));
            }
            None => {}
        }
        let declared = self.rules.declared(question);
        assert!(
            declared.and_then(|declared| declared.assumption).is_none(),
            "a question that assumes something of itself runs in a round, not built yet"
        );
        let Some(rule) = self.rules.start(&mut self.frames, question) else {
            return self.goes_on(id, Reply::Answer(Self::refused(Reason::NoEntry)));
        };
        let scope = self.names.scope_of(&view);
        let open = self.names.open(context.open, key, None);
        let place = self.names.enter(context.place);
        let stage = declared.map_or(Stage::PROPAGATION, |declared| declared.stage);
        let task = self.task_mut(id);
        task.frames.push(Frame {
            rule,
            question,
            asker: context,
        });
        task.context = Context {
            scope,
            forces: context.forces,
            open,
            place,
            stage,
        };
        task.state = State::Resume(Reply::Start);
    }

    fn tell(&mut self, id: TaskId, fact: FactRef, value: ValueId) {
        let fact = self.fact_seen(fact);
        let space = self.task(id).space;
        if !self.holds_no_hole(fact, value) {
            return self.conflict(space, Failure::Conflict(fact, value));
        }
        if self.made_here(space, fact) {
            if self.told_in(space, fact, value) {
                return self.stays(id, Reply::Done);
            }
            return self.conflict(space, Failure::Conflict(fact, value));
        }
        // Made outside the frame: another block's fact, or the block's own
        // outside its try, fails; a hole made around the frame, or the
        // block's own inside an attempt, is asked, and steps only where the
        // fact holds the value already.
        match self
            .held(space, fact)
            .and_then(|held| self.improve(fact, held, value).map(|joined| (held, joined)))
        {
            Some((held, joined)) if joined == held && self.tell_conflicts(id, fact).is_none() => {
                self.stays(id, Reply::Done)
            }
            _ => self.conflict(space, Failure::Conflict(fact, value)),
        }
    }

    /// Where a tell outside its frame fails whatever the store holds.
    fn tell_conflicts(&self, id: TaskId, fact: Fact) -> Option<()> {
        let task = self.task(id);
        let own = match fact {
            Fact::Owned { block, .. } => self.names.outermost(task.context.open) == Some(block),
            Fact::Made(cell) => cell.is_hole(),
            Fact::Unmade(_) => false,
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
    /// `attempted`).
    fn open(&mut self, id: TaskId) {
        let task = self.task(id);
        assert_eq!(
            task.context.stage,
            Stage::PROPAGATION,
            "an attempt of a later stage opens a trial, not built yet"
        );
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
        let space = self.spaces.insert(Space::new(name, Some(around), kind));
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
