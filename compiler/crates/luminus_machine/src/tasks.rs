//! Tasks and the step of a task (`Engine.v`, "the step of a task").
//!
//! A task is a paused run: the verb its innermost run waits on, or the
//! answer it came to (`Program`); that run (`Run`, a frame in the
//! listing's tables, with the rule it answers for); its frames, what it
//! returns to (`Frame`, the model's, innermost last); the questions open
//! above it with what each assumes; its group, its name, the block it
//! works for and what started it. A rule's run is a `#[waits]` function
//! the listing drives: a question asked runs its rule in the same task,
//! the asker's run kept in the frame it returns to (`Back`), so a task's
//! runs are a stack and its frames are copied as bytes.
//!
//! A step is read first (`plan`), from the state alone, and taken after
//! (`apply`): a task that cannot step is found so by the same reads that
//! step it, so nothing decides twice.
//!
//! **The equation's run** keeps what it would write in its frame
//! (`Frame::Equation`, its `Kept` writes): a tell, a hole made, a head
//! read, a fact told, an action posted, a decision; a question it asks
//! runs in the same task, under the frames of the questions it asks, and
//! one that assumes something of itself runs as a round in the task
//! (`Frame::Round`), which keeps how many writes the run had kept when it
//! began. Every reader finds the run through those frames
//! (`equation_run`). Accepted, it tells its two values one and writes
//! what it kept, in its group alone.
//!
//! Time: a step costs its verb: a read, one find in the view and a lookup
//! of the class's summary; a tell, the store's (`tell.rs`); a question
//! asked, its rule started; a return, the run below taken up.

use luminus_rules::engine::{Answer, Owned, Posed, Posing, Reply, Rules, ValueId, Verb};
use luminus_rules::{DecidedHole, Hole, Place, Refusal, Runs, Until};

use crate::engine::{At, Engine, Name, Target};
use crate::explanation::{Met, Source, Sources, Subject};
use crate::groups::{GroupKind, RoundStart, Work};
use crate::language::Language;
use crate::reading::{HeadRead, Imitated, taken_back};
use crate::store::{Equality, Held, Kind, holes_in};
use crate::tell::Teller;

/// What a task's innermost run waits on, or the answer it came to.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Program {
    Verb(Verb),
    Ret(Answer),
}

/// Which rule of a question or an action a run is, and whether it is the
/// rule's guard (`rules/DRules.v`, `rule_of`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Dispatch {
    pub(crate) posed: Posed,
    pub(crate) at: u32,
    pub(crate) guarding: bool,
}

/// A rule's run: its frame in the listing's tables, and the rule.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Run {
    pub(crate) frame: luminus_rules::engine::FrameRef,
    pub(crate) rule: Option<Dispatch>,
}

/// What an equation's run would write, kept until it accepts
/// (`Engine.v`, `kept_write`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Kept {
    Tell(ValueId, ValueId),
    Made(Hole),
    /// A hole's head read, with the head and its number of parts.
    Read(Imitated, ValueId, u32),
    Fact(Owned, ValueId),
    Post(Posed),
    Decide(DecidedHole, ValueId),
}

/// What a task returns to (`Engine.v`, `frame`).
#[derive(Clone, Debug)]
pub(crate) enum Frame {
    /// A question asked: the asker's run, none where the asker gives the
    /// answer on as it came; how many questions were open above the
    /// asker; and the asker's name.
    Back {
        asker: Option<Run>,
        asked: usize,
        name: Name,
    },
    /// A round run inside an equation's run: the question, what it
    /// assumes, the asker as `Back` keeps it, and how many writes the run
    /// had kept when it began.
    Round {
        question: Posed,
        assumed: ValueId,
        asker: Option<Run>,
        asked: usize,
        name: Name,
        mark: usize,
    },
    /// The body of a group.
    Main(At),
    /// A check of a required answer.
    Require(Posed, ValueId),
    /// An equation's run, with what it keeps.
    Equation {
        one: ValueId,
        other: ValueId,
        about: Option<Hole>,
        kept: Vec<Kept>,
    },
    /// An action's run.
    Action,
    /// A block's question.
    Block(u32),
    /// A choice's run that has written nothing yet: it reads and waits in
    /// the group the choice was posted in, and its trial is opened at its
    /// first write (`Engine.v`, `ChoiceOf`).
    Choice(Posed),
    /// A body run until a stage (`Engine.v`, `KnownByOf`): the stage, the
    /// run as it was where the frame opened, which takes up the body's
    /// answer or "not known", and how many questions were open there.
    KnownBy {
        until: Until,
        copy: Run,
        asked: usize,
    },
}

/// What started a task's run (`Engine.v`, `origin`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Origin {
    /// A block's question.
    Own,
    Performing(Posed),
    /// The language's equation, with the hole two makers side by side
    /// met at, where its tell was that meeting.
    Equating(Option<Hole>),
}

/// A paused run (`Engine.v`, `task`).
#[derive(Clone, Debug)]
pub(crate) struct Task {
    pub(crate) program: Program,
    pub(crate) run: Option<Run>,
    pub(crate) stack: Vec<Frame>,
    /// The questions open above it, innermost last, with what each
    /// assumes.
    pub(crate) asked: Vec<(Posed, Option<ValueId>)>,
    pub(crate) group: At,
    pub(crate) name: Name,
    pub(crate) works_for: u32,
    pub(crate) origin: Origin,
    /// Explaining, what its run read (`Engine.v`, `depends`).
    pub(crate) depends: Sources,
}

/// How a run waiting for a group takes up its answer: an attempt's, as
/// what it gave; a question's run in a round, as its answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Resumes {
    Ended,
    Answer,
}

/// A run waiting for the group it opened (`Engine.v`, `waiter`).
#[derive(Clone, Debug)]
pub(crate) struct Waiter {
    pub(crate) group: At,
    pub(crate) task: Task,
    pub(crate) resumes: Resumes,
}

/// What a fact told comes to where it is not refused (`fact_told`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FactTold {
    /// Told where the tell is taken.
    Takes,
    /// Another block's fact, or one the view refuses: a conflict.
    Conflict,
    /// The block's own fact, held at least as told already.
    Holds,
}

/// A step a task may take, read from the state (`step_task`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Plan {
    Return,
    Ask(Posed),
    Require(Posed, ValueId),
    Read(Reply),
    /// A read of what the group froze (`frozen_read`).
    Frozen(At, Reply),
    Head(Imitated, ValueId, u32),
    Make(Hole),
    Tell(Hole, ValueId),
    Unmeasured(ValueId),
    TellFact(Owned, ValueId, FactTold),
    Decide(DecidedHole, ValueId),
    Post(Posed),
    Open,
    /// A frame opened around the run's next calls (`KnownBy`).
    KnownBy(Until),
}

/// What a round does with its body's answer (`round_end_of`).
pub(crate) enum RoundEnd {
    Settles(Answer),
    Again(ValueId),
}

/// The choice whose run `task` is, where it has written nothing yet
/// (`choice_run`).
pub(crate) fn choice_run(task: &Task) -> Option<Posed> {
    match task.stack.first() {
        Some(Frame::Choice(action)) => Some(*action),
        _ => None,
    }
}

/// Whether `task` runs inside a frame (`reads_until`): a stage is left
/// inside its group while it does.
pub(crate) fn reads_until(task: &Task) -> bool {
    task.stack
        .iter()
        .any(|frame| matches!(frame, Frame::KnownBy { .. }))
}

/// What a read at a barrier reads (`barrier_target`): a fact read whole, a
/// hole's settled value, a hole's head.
pub(crate) fn barrier_target(program: Program) -> Option<Target> {
    match program {
        Program::Verb(Verb::WholeValue(_, fact)) => Some(Target::Fact(fact)),
        Program::Verb(Verb::SettledValue(_, hole) | Verb::Head(hole)) => Some(Target::Hole(hole)),
        _ => None,
    }
}

/// The writes an equation's run keeps, under the frames of the questions
/// it asks (`keeping`); none where the frames are of no equation's run.
pub(crate) fn keeping(stack: &mut [Frame]) -> Option<&mut Vec<Kept>> {
    for frame in stack.iter_mut().rev() {
        match frame {
            Frame::Back { .. } | Frame::Round { .. } => {}
            Frame::Equation { kept, .. } => return Some(kept),
            _ => return None,
        }
    }
    None
}

/// The two members of the equation whose run the frames are
/// (`equation_run`).
pub(crate) fn equation_run(stack: &[Frame]) -> Option<(ValueId, ValueId)> {
    for frame in stack.iter().rev() {
        match frame {
            Frame::Back { .. } | Frame::Round { .. } => {}
            Frame::Equation { one, other, .. } => return Some((*one, *other)),
            _ => return None,
        }
    }
    None
}

fn kept_length(stack: &[Frame]) -> usize {
    for frame in stack.iter().rev() {
        match frame {
            Frame::Back { .. } | Frame::Round { .. } => {}
            Frame::Equation { kept, .. } => return kept.len(),
            _ => return 0,
        }
    }
    0
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    // ------------------------------------------------------------ reads

    /// What `posed` is, where the language lists it.
    pub(crate) fn posing(&self, posed: Posed) -> Option<Posing> {
        self.reading
            .rules
            .declared(posed)
            .map(|declared| declared.posing)
    }

    /// Where `task`'s run stands (`run_place`): at the innermost question
    /// it answers that the language places, else at its action's place.
    pub(crate) fn run_place(&self, task: &Task) -> Option<Place> {
        task.asked
            .iter()
            .rev()
            .find_map(|(question, _)| self.place_of(*question))
            .or_else(|| match task.origin {
                Origin::Performing(action) => self.place_of(action),
                _ => None,
            })
    }

    /// A task of a choice's run: its attempts are trials (`choosing`).
    pub(crate) fn choosing(&self, task: &Task) -> bool {
        match task.origin {
            Origin::Performing(action) => {
                matches!(self.posing(action), Some(Posing::Choice { .. }))
            }
            _ => false,
        }
    }

    /// A verb that would open a task or a group, in an equation's run:
    /// it waits there for ever (`waits_for_ever`).
    pub(crate) fn waits_for_ever(task: &Task) -> bool {
        equation_run(&task.stack).is_some()
            && matches!(
                task.program,
                Program::Verb(Verb::Require(..) | Verb::Open(_))
            )
    }

    /// An attempt of a choice's run, which its group's own step opens
    /// (`opener`).
    pub(crate) fn opener(&self, task: &Task) -> bool {
        matches!(task.program, Program::Verb(Verb::Open(_)))
            && self.choosing(task)
            && choice_run(task).is_none()
    }

    /// A choice's run that has written nothing and whose next step writes:
    /// it waits for the barrier to open its trial (`ready_choice`). A read
    /// writes nothing, nor a question asked as a call; a question that
    /// opens a round, a requirement, a post, a hole made, a tell, a fact
    /// told, a decision and an attempt each write.
    pub(crate) fn ready_choice(&self, task: &Task) -> bool {
        if choice_run(task).is_none() {
            return false;
        }
        match task.program {
            Program::Ret(_) => false,
            Program::Verb(Verb::Ask(question)) => {
                let answered = task.asked.iter().any(|(asked, _)| *asked == question);
                let round = matches!(
                    self.posing(question),
                    Some(Posing::Question {
                        assumption: Some(_),
                        ..
                    })
                );
                !answered && round
            }
            Program::Verb(
                Verb::Head(_)
                | Verb::AtLeast(..)
                | Verb::FinalValue(_)
                | Verb::Bound(_)
                | Verb::SettledValue(..)
                | Verb::WholeValue(..)
                | Verb::KnownBy(..),
            ) => false,
            Program::Verb(_) => true,
        }
    }

    /// A body that answered, which its group takes (`answering`).
    pub(crate) fn answering(task: &Task) -> bool {
        match (task.program, task.stack.as_slice()) {
            (Program::Ret(_), [Frame::Block(_)]) => true,
            (Program::Ret(_), [.., Frame::Main(group)]) => task.group != *group,
            _ => false,
        }
    }

    /// The group whose work `at` is: itself, or the first group around it
    /// that is neither a trial nor a round (`frame_of`).
    pub(crate) fn frame_of(&self, at: At) -> At {
        self.chain(at)
            .into_iter()
            .find(|g| !self.through(*g))
            .unwrap_or(at)
    }

    /// A trial or a round: seen through (`through`).
    pub(crate) fn through(&self, at: At) -> bool {
        matches!(
            self.store(at.block).group(at.group).kind,
            Kind::Trial | Kind::Round
        )
    }

    /// What `at`'s view holds of `fact`, Root's facts with the layers of
    /// its chain (`held`).
    pub(crate) fn held(&self, at: At, fact: Owned) -> Option<ValueId> {
        match self
            .store(at.block)
            .view_join(&self.reading, &self.state.root, at.group, fact)
        {
            Held::At(value) => Some(value),
            Held::Unheld | Held::Clashed => None,
        }
    }

    /// A block's fact as `task` sees it: its own block's, or another's
    /// once that block has left (`seen`).
    fn seen(&self, task: &Task, fact: Owned) -> Option<ValueId> {
        let owner = self.owner(fact)?;
        (owner == task.works_for || self.gone(owner))
            .then(|| self.held(task.group, fact))
            .flatten()
    }

    /// Where a tell of a block's fact is taken: in the block's try, or,
    /// for a fact read whole, where a try of the block stands around the
    /// frame (`takes_tell`).
    pub(crate) fn takes_tell(&self, at: At, fact: Owned) -> bool {
        if self.owner(fact) != Some(at.block) {
            return false;
        }
        let frame = self.frame_of(at);
        let store = self.store(at.block);
        if store.group(frame.group).kind == Kind::Try {
            return true;
        }
        self.reading.rules.least(fact.kind()).is_some()
            && store
                .group(frame.group)
                .chain
                .iter()
                .any(|&g| store.group(g).kind == Kind::Try && !store.failed_at(g))
    }

    /// What a fact told in `at` comes to (`fact_told`); none where the
    /// block's own fact told in an attempt inside its try is not held at
    /// least as told yet, which waits.
    fn fact_told(&self, at: At, mine: bool, fact: Owned, value: ValueId) -> Option<FactTold> {
        if self.takes_tell(at, fact) {
            return Some(FactTold::Takes);
        }
        if !mine {
            return Some(FactTold::Conflict);
        }
        let held = self.held(at, fact)?;
        match self.reading.fact_join(fact, held, value) {
            None => Some(FactTold::Conflict),
            Some(joined) if joined == held => Some(FactTold::Holds),
            Some(_) => None,
        }
    }

    /// What a fact told comes to, done in `at`.
    /// What a fact told from `from` comes to, done in `at`.
    pub(crate) fn tell_fact(
        &mut self,
        at: At,
        fact: Owned,
        value: ValueId,
        told: FactTold,
        from: Sources,
    ) {
        match told {
            FactTold::Takes => {
                let root = std::mem::take(&mut self.state.root);
                let (reading, store) = self.split(at.block);
                let fits = store.told_in(reading, &root, at.group, fact, value, from);
                self.state.root = root;
                if !fits {
                    self.state.blocks[at.block as usize]
                        .store
                        .clashed(at.group, fact, from);
                }
            }
            FactTold::Conflict => {
                let store = &mut self.state.blocks[at.block as usize].store;
                let read = store.kept(Source::Read(Subject::Fact(fact)), Sources::NONE);
                let from = store.sources.both(from, read);
                self.met_conflict(at, Met::Clash(fact), from, Some(Subject::Fact(fact)));
            }
            FactTold::Holds => {}
        }
    }

    /// A read of what a group of the reader's chain froze: the innermost
    /// freeze, read whenever the read comes, with what the freezing
    /// group's decision rests on (`frozen_read`).
    fn frozen_read(&self, task: &Task) -> Option<Plan> {
        let target = barrier_target(task.program)?;
        let (freezing, value) = self.frozen_at(task.group, target)?;
        let reply = match task.program {
            Program::Verb(Verb::WholeValue(..)) => Reply::Value(value),
            _ => Reply::Datum(self.reading.value(value)),
        };
        Some(Plan::Frozen(freezing, reply))
    }

    /// What `task` waits on where it cannot step (`waits_on`).
    pub(crate) fn waits_on(&self, task: &Task) -> Vec<Target> {
        let at = task.group;
        let store = self.store(at.block);
        match task.program {
            Program::Verb(
                Verb::AtLeast(fact, _)
                | Verb::FinalValue(fact)
                | Verb::TellFact(fact, _)
                | Verb::WholeValue(_, fact),
            ) => vec![Target::Fact(fact)],
            Program::Verb(Verb::Head(hole) | Verb::SettledValue(_, hole)) => {
                let mut parts = Vec::new();
                store
                    .class_members(at.group, self.reading.hole_value(hole))
                    .into_iter()
                    .filter_map(|member| match self.reading.shape(member, &mut parts) {
                        crate::language::Shape::Hole(found) => Some(Target::Hole(found)),
                        _ => None,
                    })
                    .collect()
            }
            Program::Verb(Verb::Bound(decided) | Verb::Decide(_, decided, _)) => {
                vec![Target::Hole(decided.hole())]
            }
            Program::Verb(Verb::Tell(_, hole, value)) => match holes_in(&self.reading, value) {
                Some(holes) => std::iter::once(hole)
                    .chain(holes)
                    .filter(|h| !store.made_around(at.group, *h))
                    .map(Target::Hole)
                    .collect(),
                None => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// A read of a class: it goes on once any hole of it is told
    /// (`wakes_on_any`).
    pub(crate) fn wakes_on_any(&self, id: u32) -> bool {
        matches!(
            self.task(id).program,
            Program::Verb(Verb::Head(_) | Verb::SettledValue(..))
        )
    }

    // ------------------------------------------------------------ the step

    /// The step the task at `id` may take; none where it waits
    /// (`step_task`).
    pub(crate) fn plan(&self, id: u32) -> Option<Plan> {
        let task = self.task(id);
        let at = task.group;
        if Self::waits_for_ever(task) || self.failed_at(at) || self.ready_choice(task) {
            return None;
        }
        let store = self.store(at.block);
        let kept = equation_run(&task.stack).is_some();
        let verb = match task.program {
            Program::Ret(_) => {
                return match task.stack.last() {
                    Some(Frame::Block(_)) => None,
                    Some(Frame::Main(group)) => (*group == at).then_some(Plan::Return),
                    _ => Some(Plan::Return),
                };
            }
            Program::Verb(verb) => verb,
        };
        match verb {
            Verb::Ask(question) => Some(Plan::Ask(question)),
            Verb::Require(question, answer) => Some(Plan::Require(question, answer)),
            Verb::AtLeast(fact, value) => {
                if self.conflicting_in(at, Target::Fact(fact)) {
                    return None;
                }
                let held = self.seen(task, fact)?;
                (self.reading.fact_join(fact, value, held) == Some(held))
                    .then_some(Plan::Read(Reply::Done))
            }
            Verb::FinalValue(fact) => {
                if self.conflicting_in(at, Target::Fact(fact)) {
                    return None;
                }
                let held = self.seen(task, fact)?;
                self.reading
                    .rules
                    .is_final(fact.kind(), held, self.reading.world)
                    .then_some(Plan::Read(Reply::Value(held)))
            }
            Verb::Head(hole) => {
                if let Some(plan) = self.frozen_read(task) {
                    return Some(plan);
                }
                if self.conflicting_in(at, Target::Hole(hole)) {
                    return None;
                }
                match self
                    .reading
                    .head_read(hole, |decided| store.decision_of(at.group, decided.hole()))?
                {
                    HeadRead::Decision(decision) => {
                        Some(Plan::Read(Reply::Datum(self.reading.value(decision))))
                    }
                    HeadRead::Class(imitated) => {
                        let (head, parts) = store.class_head(&self.reading, at.group, hole)?;
                        Some(Plan::Head(imitated, head, parts))
                    }
                }
            }
            Verb::Bound(decided) => {
                if self.conflicting_in(at, Target::Hole(decided.hole())) {
                    return None;
                }
                let value = store.decision_of(at.group, decided.hole())?;
                Some(Plan::Read(Reply::Datum(self.reading.value(value))))
            }
            Verb::MakeHole {
                description,
                making,
                order,
                ..
            } => Some(Plan::Make(self.reading.hole(
                task.works_for,
                description,
                making,
                order,
            ))),
            Verb::Tell(_, hole, value) => {
                if kept {
                    return Some(Plan::Tell(hole, value));
                }
                match holes_in(&self.reading, value) {
                    None => Some(Plan::Unmeasured(value)),
                    Some(holes) => std::iter::once(hole)
                        .chain(holes)
                        .all(|h| store.made_around(at.group, h))
                        .then_some(Plan::Tell(hole, value)),
                }
            }
            Verb::TellFact(fact, value) => {
                let mine = self.owner(fact) == Some(task.works_for);
                let told = self.fact_told(at, mine, fact, value)?;
                Some(Plan::TellFact(fact, value, told))
            }
            Verb::Decide(_, decided, value) => (kept
                || store.made_around(at.group, decided.hole()))
            .then_some(Plan::Decide(decided, value)),
            Verb::Post(action) => Some(Plan::Post(action)),
            Verb::Open(_) => (!self.choosing(task)).then_some(Plan::Open),
            Verb::KnownBy(_, until) => Some(Plan::KnownBy(until)),
            Verb::SettledValue(..) | Verb::WholeValue(..) => self.frozen_read(task),
            Verb::Close(_) => unreachable!("a close is answered where it is asked"),
        }
    }

    /// The step `plan` of the task at `id` taken.
    pub(crate) fn apply(&mut self, id: u32, plan: Plan) {
        let at = self.task(id).group;
        match plan {
            Plan::Return => {
                let Program::Ret(answer) = self.task(id).program else {
                    unreachable!("a return of an answer")
                };
                self.back_to(id, answer);
            }
            Plan::Ask(question) => self.enter_rule(id, question),
            Plan::Frozen(freezing, reply) => {
                self.read_after_conflicts(id, freezing);
                self.goes_on(id, reply);
            }
            Plan::Require(question, answer) => {
                let task = self.task(id).clone();
                self.goes_on(id, Reply::Done);
                self.add_task(Task {
                    program: Program::Verb(Verb::Ask(question)),
                    run: None,
                    stack: vec![Frame::Require(question, answer)],
                    asked: task.asked,
                    group: at,
                    name: task.name.under(0),
                    works_for: task.works_for,
                    origin: task.origin,
                    depends: task.depends,
                });
            }
            Plan::Read(reply) => {
                let read = match self.task(id).program {
                    Program::Verb(Verb::AtLeast(fact, _) | Verb::FinalValue(fact)) => {
                        Subject::Fact(fact)
                    }
                    Program::Verb(Verb::Bound(decided)) => {
                        Subject::Value(self.reading.hole_value(decided.hole()))
                    }
                    Program::Verb(Verb::Head(hole)) => {
                        Subject::Value(self.reading.hole_value(hole))
                    }
                    _ => unreachable!("a read by threshold"),
                };
                self.read_by(id, read);
                self.goes_on(id, reply);
            }
            Plan::Head(hole, head, parts) => {
                let imitation = self.reading.imitation(hole, head, parts);
                let reply = Reply::Datum(self.reading.value(imitation));
                let read = Subject::Value(self.reading.hole_value(hole.hole()));
                self.read_by(id, read);
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Read(hole, head, parts)),
                    None => {
                        let from = self.state.blocks[at.block as usize]
                            .store
                            .kept(Source::Read(read), Sources::NONE);
                        self.read_head(at, from, hole, head, parts);
                    }
                }
                self.goes_on(id, reply);
            }
            Plan::Make(hole) => {
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Made(hole)),
                    None => {
                        let (reading, store) = self.split(at.block);
                        store.made_in(reading, at.group, hole);
                    }
                }
                self.goes_on(id, Reply::Made(hole));
            }
            Plan::Tell(hole, value) => {
                let one = self.reading.hole_value(hole);
                let about = match self.task(id).origin {
                    Origin::Equating(about) => about,
                    _ => None,
                };
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Tell(one, value)),
                    None => {
                        let from = self.sources_of(id);
                        let (reading, store) = self.split(at.block);
                        store.tell(reading, at.group, Teller { from, about }, one, value);
                    }
                }
                self.goes_on(id, Reply::Done);
            }
            Plan::Unmeasured(value) => {
                let value = self.reading.value(value);
                self.fault(crate::Fault::Unmeasured(value));
            }
            Plan::TellFact(fact, value, told) => {
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Fact(fact, value)),
                    None => {
                        let from = self.sources_of(id);
                        self.tell_fact(at, fact, value, told, from);
                    }
                }
                self.goes_on(id, Reply::Done);
            }
            Plan::Decide(decided, value) => {
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Decide(decided, value)),
                    None => {
                        let from = self.sources_of(id);
                        let (reading, store) = self.split(at.block);
                        store.decide(
                            reading,
                            at.group,
                            Teller::from(from),
                            None,
                            decided.hole(),
                            value,
                        );
                    }
                }
                self.goes_on(id, Reply::Done);
            }
            Plan::Post(action) => {
                let (works_for, depends) = (self.task(id).works_for, self.task(id).depends);
                match keeping(&mut self.task_mut(id).stack) {
                    Some(kept) => kept.push(Kept::Post(action)),
                    None => self.post_in(at, action, works_for, depends),
                }
                self.goes_on(id, Reply::Done);
            }
            Plan::Open => self.attempted(id),
            Plan::KnownBy(until) => self.known_by(id, until),
        }
    }

    /// A frame opened by the task at `id` (`KnownBy`): the run as it is
    /// is copied into the frame, and the run itself goes on with the body,
    /// in the task's own names.
    fn known_by(&mut self, id: u32, until: Until) {
        let run = self.task(id).run.expect("a frame is a run's");
        let copy = self.copy_run(run);
        let asked = self.task(id).asked.len();
        self.task_mut(id)
            .stack
            .push(Frame::KnownBy { until, copy, asked });
        self.goes_on(id, Reply::Run);
    }

    /// The innermost frame of `until` of the task at `id` answered "not
    /// known" (`cut`): the body is dropped, with the runs of the questions
    /// it asked, and the run as the frame kept it goes on.
    pub(crate) fn cut(&mut self, id: u32, until: Until) {
        let mut task = self.take_task(id);
        let at = task
            .stack
            .iter()
            .rposition(
                |frame| matches!(frame, Frame::KnownBy { until: named, .. } if *named == until),
            )
            .expect("a frame of the stage cut");
        self.remove_run(task.run.take());
        for frame in task.stack.drain(at + 1..).collect::<Vec<_>>() {
            self.drop_frame(frame);
        }
        let Some(Frame::KnownBy { copy, asked, .. }) = task.stack.pop() else {
            unreachable!("the frame of the stage cut")
        };
        task.asked.truncate(asked);
        let (program, run) = self.continue_with(Some(copy), Reply::NotKnown);
        task.program = program;
        task.run = run;
        task.name = task.name.advance();
        self.state.tasks[id as usize] = Some(task);
    }

    /// The run of `run` taken up with `reply`; a run that gives the
    /// answer on as it came gives it as its own.
    pub(crate) fn continue_with(
        &mut self,
        run: Option<Run>,
        reply: Reply,
    ) -> (Program, Option<Run>) {
        match run {
            Some(run) => self.take_up(run, reply),
            None => match reply {
                Reply::Answer(answer) | Reply::Ended(answer) => (Program::Ret(answer), None),
                other => unreachable!("only an answer is given on as it came: {other:?}"),
            },
        }
    }

    /// The task at `id` goes on with `reply`, at its next position
    /// (`goes_on`).
    pub(crate) fn goes_on(&mut self, id: u32, reply: Reply) {
        if self.trace.is_some() {
            self.trace_reply(id, reply);
        }
        let run = self.task_mut(id).run.take();
        let (program, run) = self.continue_with(run, reply);
        let task = self.task_mut(id);
        task.program = program;
        task.run = run;
        task.name = task.name.advance();
    }

    /// A read of `hole`'s head at `head` with `parts` parts, from `from`,
    /// written in `at` (`read_head`).
    pub(crate) fn read_head(
        &mut self,
        at: At,
        from: Sources,
        hole: Imitated,
        head: ValueId,
        parts: u32,
    ) {
        let holes = self.reading.parts(hole, head, parts);
        let (reading, store) = self.split(at.block);
        store.read_head(reading, at.group, from, hole.hole(), head, &holes);
    }

    /// An action posted in `at` by a run of `block` that read `depends`:
    /// run once in each group, at the first stage by a task of its own, at
    /// a later stage left as a choice (`post_in`).
    pub(crate) fn post_in(&mut self, at: At, action: Posed, block: u32, depends: Sources) {
        if self.work(at).posted.contains(&action) {
            return;
        }
        self.work_mut(at).posted.push(action);
        match self.posing(action) {
            Some(Posing::Choice { .. }) => self.state.choices.push((at, action)),
            _ => {
                let name = self.work(at).gid.under(1).under_action(action).under(0);
                let (program, run) = self.start_rule(action);
                self.add_task(Task {
                    program,
                    run,
                    stack: vec![Frame::Action],
                    asked: Vec::new(),
                    group: at,
                    name,
                    works_for: block,
                    origin: Origin::Performing(action),
                    depends,
                });
            }
        }
    }

    /// The language's equation of `one` and `other`, posted in `at`, run as
    /// a task of the group (`equation_task`): the store has posted the pair
    /// in `at`'s layer.
    pub(crate) fn equation_task(
        &mut self,
        at: At,
        one: ValueId,
        other: ValueId,
        about: Option<Hole>,
    ) {
        let name = self
            .work(at)
            .gid
            .under(3)
            .under_value(one)
            .under_value(other)
            .under(0);
        let (program, run) = self.start_equation(one, other);
        self.add_task(Task {
            program,
            run,
            stack: vec![Frame::Equation {
                one,
                other,
                about,
                kept: Vec::new(),
            }],
            asked: Vec::new(),
            group: at,
            name,
            works_for: at.block,
            origin: Origin::Equating(about),
            depends: Sources::NONE,
        });
    }

    /// The task at `id` asks `question`: answered at once where it is open
    /// above, else its rule runs under the asker; a question that assumes
    /// something of itself runs its rule in a round (`enter_rule`).
    fn enter_rule(&mut self, id: u32, question: Posed) {
        let open = self
            .task(id)
            .asked
            .iter()
            .rev()
            .find(|(asked, _)| *asked == question)
            .map(|(_, assumed)| *assumed);
        match open {
            Some(Some(assumed)) => {
                self.counts.answered_at_once += 1;
                self.goes_on(id, Reply::Answer(Ok(assumed)));
            }
            Some(None) => {
                self.counts.answered_at_once += 1;
                self.goes_on(id, Reply::Answer(Err(taken_back())));
            }
            None => {
                let assumption = match self.posing(question) {
                    Some(Posing::Question { assumption, .. }) => assumption,
                    _ => None,
                };
                match assumption {
                    None => {
                        self.counts.rules_run += 1;
                        let (program, run) = self.start_rule(question);
                        let task = self.task_mut(id);
                        let asker = task.run.take();
                        task.stack.push(Frame::Back {
                            asker,
                            asked: task.asked.len(),
                            name: task.name.clone(),
                        });
                        task.asked.push((question, None));
                        task.name = task.name.under(0);
                        task.program = program;
                        task.run = run;
                    }
                    Some(assumed) if equation_run(&self.task(id).stack).is_some() => {
                        self.counts.rounds += 1;
                        let (program, run) = self.start_rule(question);
                        let task = self.task_mut(id);
                        let asker = task.run.take();
                        let mark = kept_length(&task.stack);
                        task.stack.push(Frame::Round {
                            question,
                            assumed,
                            asker,
                            asked: task.asked.len(),
                            name: task.name.clone(),
                            mark,
                        });
                        task.asked.push((question, Some(assumed)));
                        task.name = task.name.under(0);
                        task.program = program;
                        task.run = run;
                    }
                    Some(assumed) => {
                        self.counts.rounds += 1;
                        let task = self.take_task(id);
                        let gid = task.name.under(0);
                        let place = self.run_place(&task);
                        let group = self.open_group(
                            task.group,
                            Kind::Round,
                            Work::new(
                                gid.clone(),
                                GroupKind::Round {
                                    question,
                                    assumed,
                                    start: RoundStart {
                                        asked: task.asked.clone(),
                                        works_for: task.works_for,
                                        origin: task.origin,
                                        name: gid.under(0),
                                        depends: task.depends,
                                    },
                                },
                                place,
                            ),
                        );
                        self.start_round(group, question, assumed);
                        self.state.awaiting.push(Waiter {
                            group,
                            task: Task {
                                program: Program::Ret(Ok(assumed)),
                                name: task.name.advance(),
                                ..task
                            },
                            resumes: Resumes::Answer,
                        });
                    }
                }
            }
        }
    }

    /// The task of a round `group` of `question` that assumes `assumed`:
    /// the question's rule, its body.
    pub(crate) fn start_round(&mut self, group: At, question: Posed, assumed: ValueId) {
        let GroupKind::Round { start, .. } = &self.work(group).kind else {
            unreachable!("a round's group")
        };
        let start = start.clone();
        let (program, run) = self.start_rule(question);
        let mut asked = start.asked;
        asked.push((question, Some(assumed)));
        self.add_task(Task {
            program,
            run,
            stack: vec![Frame::Main(group)],
            asked,
            group,
            name: start.name,
            works_for: start.works_for,
            origin: start.origin,
            depends: start.depends,
        });
    }

    /// An attempt of the task at `id` opens a group: a block's try where it
    /// is the first step of the block's question, else a frame
    /// (`attempted`). The run as it is at the attempt is copied, and waits
    /// for the group; the run itself goes on with the body.
    fn attempted(&mut self, id: u32) {
        let task = self.take_task(id);
        let gid = task.name.advance();
        let frame = self.frame_of(task.group);
        let block_try = self.store(frame.block).group(frame.group).kind == Kind::Block
            && task.asked.len() == 1
            && task.name.first();
        let place = self.run_place(&task);
        let (kind, work_kind) = if block_try {
            (Kind::Try, GroupKind::Try)
        } else {
            (Kind::Frame, GroupKind::Frame)
        };
        let group = self.open_group(task.group, kind, Work::new(gid.clone(), work_kind, place));
        let run = task.run.expect("an attempt is a run's");
        let copy = self.copy_run(run);
        let (program, body) = self.take_up(
            Run {
                frame: run.frame,
                rule: None,
            },
            Reply::Run,
        );
        self.add_task(Task {
            program,
            run: body,
            stack: vec![Frame::Main(group)],
            asked: task.asked.clone(),
            group,
            name: gid.under(0),
            works_for: task.works_for,
            origin: task.origin,
            depends: task.depends,
        });
        self.state.awaiting.push(Waiter {
            group,
            task: Task {
                run: Some(copy),
                name: gid.advance(),
                ..task
            },
            resumes: Resumes::Ended,
        });
    }

    /// The task at `id` returns `answer` to its top frame (`back_to`).
    pub(crate) fn back_to(&mut self, id: u32, answer: Answer) {
        let mut task = self.take_task(id);
        let at = task.group;
        let Some(top) = task.stack.pop() else {
            return self.drop_task(task);
        };
        match top {
            Frame::KnownBy { copy, asked, .. } => {
                task.asked.truncate(asked);
                task.name = task.name.advance();
                let (program, run) = self.continue_with(Some(copy), Reply::Ended(answer));
                task.program = program;
                task.run = run;
                self.state.tasks[id as usize] = Some(task);
            }
            Frame::Back { asker, asked, name } => {
                task.asked.truncate(asked);
                task.name = name.advance();
                let (program, run) = self.continue_with(asker, Reply::Answer(answer));
                task.program = program;
                task.run = run;
                self.state.tasks[id as usize] = Some(task);
            }
            Frame::Round {
                question,
                assumed,
                asker,
                asked,
                name,
                mark,
            } => match self.round_end_of(question, assumed, answer) {
                RoundEnd::Settles(answer) => {
                    task.asked.truncate(asked);
                    task.name = name.advance();
                    let (program, run) = self.continue_with(asker, Reply::Answer(answer));
                    task.program = program;
                    task.run = run;
                    self.state.tasks[id as usize] = Some(task);
                }
                RoundEnd::Again(joined) => {
                    self.counts.rounds_again += 1;
                    if let Some(kept) = keeping(&mut task.stack) {
                        kept.truncate(mark);
                    }
                    task.stack.push(Frame::Round {
                        question,
                        assumed: joined,
                        asker,
                        asked,
                        name: name.clone(),
                        mark,
                    });
                    task.asked.truncate(asked);
                    task.asked.push((question, Some(joined)));
                    task.name = name.under(0);
                    let (program, run) = self.start_rule(question);
                    task.program = program;
                    task.run = run;
                    self.state.tasks[id as usize] = Some(task);
                }
            },
            Frame::Main(group) => {
                if self.exists(group) && !self.store(group.block).group(group.group).failed {
                    let work = self.work_mut(group);
                    work.main = Some(answer);
                    work.ends = task.name.clone();
                }
                self.drop_task(task);
            }
            Frame::Require(question, required) => {
                let from = self.sources_of_task(&task);
                self.drop_task(task);
                if !self.agrees(question, required, answer) {
                    let met = Met::Unmet {
                        question,
                        required,
                        given: answer,
                    };
                    let from = self.state.blocks[at.block as usize]
                        .store
                        .passed_on(at.group, from, answer);
                    self.met_conflict(at, met, from, None);
                }
            }
            Frame::Equation {
                one,
                other,
                about,
                kept,
            } => {
                let from = self.sources_of_task(&task);
                let depends = task.depends;
                self.drop_task(task);
                match (answer, about) {
                    (Ok(_), _) => {
                        let (reading, store) = self.split(at.block);
                        store.tell(reading, at.group, Teller { from, about }, one, other);
                        for write in kept {
                            self.write_kept(at, Teller { from, about }, depends, write);
                        }
                    }
                    (Err(_), Some(hole)) => {
                        let hole = self.reading.holes.description(hole);
                        self.fault(crate::Fault::OneHoleTwoUnknowns(hole));
                    }
                    (Err(refused), None) => {
                        let met = Met::Unequal {
                            hole: self.hole_of(one).or_else(|| self.hole_of(other)),
                            refused: Some(refused),
                        };
                        self.met_conflict(at, met, from, Some(Subject::Value(one)));
                    }
                }
            }
            // an action's run is the work of the group it runs in: its
            // refusal is that group's conflict, as a required answer's is
            Frame::Action => {
                let from = self.sources_of_task(&task);
                let Origin::Performing(action) = task.origin else {
                    unreachable!("an action's run performs it")
                };
                self.drop_task(task);
                if let Err(refused) = answer {
                    let from = self.state.blocks[at.block as usize]
                        .store
                        .passed_on(at.group, from, answer);
                    self.met_conflict(at, Met::Unanswered { action, refused }, from, None);
                }
            }
            Frame::Block(block) => {
                let from = self.sources_of_task(&task);
                self.drop_task(task);
                self.given_up(at, from, answer);
                self.leave(at, block, answer);
            }
            // a choice's run that answers having written nothing: taken
            // with nothing to keep, or its refusal met where it was posted,
            // as its trial's would be met around the trial
            Frame::Choice(action) => {
                self.drop_task(task);
                if let Err(refused) = answer {
                    let place = self.place_of(action);
                    let from = self.state.blocks[at.block as usize]
                        .store
                        .kept(crate::explanation::Source::Run(place), Sources::NONE);
                    self.met_conflict(at, Met::Unanswered { action, refused }, from, None);
                }
            }
        }
    }

    /// A write an accepted equation's run kept, written in `at` by
    /// `teller`, its run having read `depends`.
    fn write_kept(
        &mut self,
        at: At,
        teller: Teller<crate::engine::Words<'w, W, R>>,
        depends: Sources,
        write: Kept,
    ) {
        match write {
            Kept::Tell(one, other) => {
                let (reading, store) = self.split(at.block);
                store.equated(
                    reading,
                    at.group,
                    teller,
                    None,
                    Equality {
                        one,
                        other,
                        by_rule: false,
                        because: teller.from,
                    },
                );
            }
            Kept::Made(hole) => {
                let (reading, store) = self.split(at.block);
                store.made_in(reading, at.group, hole);
            }
            Kept::Read(hole, head, parts) => self.read_head(at, teller.from, hole, head, parts),
            Kept::Fact(fact, value) => {
                let mine = self.owner(fact) == Some(at.block);
                if let Some(told) = self.fact_told(at, mine, fact, value) {
                    self.tell_fact(at, fact, value, told, teller.from);
                }
            }
            Kept::Post(action) => self.post_in(at, action, at.block, depends),
            Kept::Decide(decided, value) => {
                let (reading, store) = self.split(at.block);
                store.decide(
                    reading,
                    at.group,
                    Teller::from(teller.from),
                    None,
                    decided.hole(),
                    value,
                );
            }
        }
    }

    /// A required answer agrees where the question's join takes the two as
    /// one (`agrees`).
    fn agrees(&self, question: Posed, required: ValueId, answer: Answer) -> bool {
        match answer {
            Ok(given) => self
                .reading
                .rules
                .answer_join(question, required, given)
                .is_some(),
            Err(_) => false,
        }
    }

    /// What a round of `question` that assumed `assumed` does with its
    /// body's answer (`round_end_of`).
    pub(crate) fn round_end_of(
        &self,
        question: Posed,
        assumed: ValueId,
        answer: Answer,
    ) -> RoundEnd {
        match answer {
            Ok(value) => match self.reading.rules.answer_join(question, assumed, value) {
                Some(joined) if joined == assumed => RoundEnd::Settles(Ok(value)),
                Some(joined) => RoundEnd::Again(joined),
                None => RoundEnd::Settles(Err(taken_back())),
            },
            Err(refusal) => RoundEnd::Settles(Err::<ValueId, Refusal>(refusal)),
        }
    }
}
