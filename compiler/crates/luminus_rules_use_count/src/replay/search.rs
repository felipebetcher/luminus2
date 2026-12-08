//! The search's driver of the engine, beside the search's index
//! (`paths/index.rs`), measured and not landed: it reads the log in
//! placement order, as the final run does (`run_engine`), but past what
//! is finished, onto the trail of the paths and the uses (`Engine::mark`),
//! and answers each question the index answers from the engine.
//!
//! **Where it goes back.** Before each event it reads it marks the engine
//! (a step). At a question it goes back to the earliest step that no
//! longer stands, and reads on from there:
//!
//! - a cut: an event a checkpoint took back;
//! - a take-up: a record whose walk was open when its end was read past,
//!   which holds more events since;
//! - a subject no rule took yet, read past, whose event a rule has said
//!   since (`Event::Nothing`, `Event::Holding`);
//! - the first class read that waited, where it read the walk's choice
//!   (`Waited`, the design's Account 4.2), asked again at each question
//!   and found;
//! - where a part walked later is marked: a question asked there stands
//!   before that `Part`.
//!
//! It runs the uses alone of the analyses, keeps no fault and takes back
//! what its class questions noted (`binding_ends_logged` does the same).
//! It reads under the refinements in force where the walk stands, and
//! puts none of a branch it reads in force: ending the walk's and putting
//! them in force again changes what the walk is told after
//! (`failing.md`, A refinement ended and put in force again). A class
//! read inside a branch is then read without that branch's facts.
//!
//! Time: O(1) for each event read and each event undone, beside the
//! replay's own; a question, O(the events cut) to find where to go back,
//! and the reading of the slot asked (`Uses::spent_by`). Space: a step
//! for each event read, with the records it is inside.

use super::{Engine, EngineMark, Waited};
use crate::layer::Counting;
use crate::log::{Event, LogForRules, NONE};
use crate::paths::index::Asked;
use crate::value::Local;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_conversion::class::Answered;
use luminus_rules_conversion::layer::{Aside, HoldsConverting};
use luminus_terms::Kind;

/// The engine the search reads, and where it can go back to.
pub(crate) struct SearchDriver {
    engine: Box<Engine>,
    /// The mark under which every change is kept: never taken back.
    _base: EngineMark,
    steps: Vec<Stood>,
    /// The step of each event of the log read, `NONE` where unread.
    step_of: Vec<u32>,
    /// How many events the log held, and the stamp of the last, when it
    /// last read it.
    read: u32,
    stamp: u32,
    /// Each record whose walk was open where its end was read past: the
    /// step there, the record, its last event then, and how many records
    /// placed nowhere yet were opened inside it.
    ends: Vec<(u32, u32, u32, u32)>,
    /// Each subject no rule took yet that was read past: its step and
    /// its event.
    pending: Vec<(u32, u32)>,
    /// The first class that waited, read as the walk's choice.
    waited: Option<(u32, Waited)>,
    /// Where it stopped at a refusal, to read again at the next question.
    stopped: Option<u32>,
    /// The records it reads placed nowhere yet, in their order, each
    /// with the record it was opened inside and whether nothing is
    /// counted there (`CountKept::unplaced`); the records looked at for
    /// them at the last question, and the records seen.
    unplaced: Vec<(u32, u32, bool)>,
    looked: u32,
    seen: u32,
    /// The stamp of the last record seen (`CountKept::record_made`).
    seen_made: u32,
    /// The records being written it placed early (`Position::early`),
    /// and the step before each was entered: a cut may take the record
    /// away, or a rule place it.
    early: Vec<u32>,
    entered_early: Vec<(u32, u32, u32)>,
    /// The `match`es open where it stands, each by the step of its
    /// `Branches` and of the `Branch` it is in (`Position::open`).
    open: Vec<(u32, u32)>,
    /// Each branch that ended: the steps of its `Branch` and its
    /// `EndBranch`, the step of its `match`, and whether its path got to
    /// its end (`on_the_path`).
    branches_ended: Vec<(u32, u32, u32, bool)>,
    /// What it read, for the account: the events, read again or not.
    pub(crate) events: u64,
}

/// Where the engine stood before an event: its mark and its place.
struct Stood {
    event: u32,
    mark: EngineMark,
    at: Position,
}

/// Where the engine stands in the records (`Engine`).
#[derive(Clone)]
struct Position {
    record: u32,
    last: u32,
    owed_only: bool,
    returns: Vec<(u32, u32, bool)>,
    counted: Vec<u32>,
    /// The records being written it placed early, at the end of the
    /// record each was opened inside (`stands_early_in`).
    early: Vec<u32>,
    open: Vec<(u32, u32)>,
}

/// What the driver said of a question, beside the index: its answer,
/// none where it does not stand where the question stands, and what it
/// read on the way.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Said {
    pub(crate) asked: Option<Asked>,
    /// Whether a class it read before the point waited (`Waited`).
    pub(crate) waited: bool,
    /// Whether it read past the end of a record still open, or past a
    /// subject no rule took yet.
    pub(crate) past_open: bool,
}

/// What the driver read of a question: an answer where it stood where
/// the question stands, and whether a class it read before waited, and
/// whether it read past an open record or a subject not taken.
enum Read<T> {
    Stood(T, bool, bool),
    Short(bool, bool),
}

/// Where the driver stands for a question: before the `Part` of a part
/// walked later, or at the end of the record being written, with all it
/// came to hold (`Point`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Target {
    Before(u32),
    EndOf(u32),
}

/// A question of the index, as the driver reads it.
#[derive(Clone, Copy)]
pub(crate) enum Question<'p> {
    Spent {
        local: Local,
        path: &'p [u32],
        whole: bool,
        before: Option<Local>,
    },
    Opened {
        local: Local,
        path: &'p [u32],
    },
    Bound {
        local: Local,
    },
}

impl SearchDriver {
    fn new() -> Self {
        let mut engine = Box::new(Engine::new());
        engine.replay.paths.search = true;
        let base = engine.mark();
        Self {
            engine,
            _base: base,
            steps: Vec::new(),
            step_of: Vec::new(),
            read: 0,
            stamp: 0,
            ends: Vec::new(),
            pending: Vec::new(),
            waited: None,
            stopped: None,
            early: Vec::new(),
            entered_early: Vec::new(),
            open: Vec::new(),
            branches_ended: Vec::new(),
            unplaced: Vec::new(),
            looked: 0,
            seen: 0,
            seen_made: 0,
            events: 0,
        }
    }

    fn position(&self) -> Position {
        let engine = &self.engine;
        Position {
            record: engine.record,
            last: engine.last,
            owed_only: engine.owed_only,
            returns: engine.returns.clone(),
            counted: engine.counted.clone(),
            early: self.early.clone(),
            open: self.open.clone(),
        }
    }

    /// Marks the engine before the event `event` (`NONE` for a record's
    /// end): the new step.
    fn step(&mut self, event: u32) -> u32 {
        let step = self.steps.len() as u32;
        let at = self.position();
        let mark = self.engine.mark();
        self.steps.push(Stood { event, mark, at });
        if let Some(of) = self.step_of.get_mut(event as usize) {
            *of = step;
        }
        step
    }

    /// Goes back to before the step `step`. O(the changes since).
    fn go_back(&mut self, step: u32) {
        let mut after = self.steps.split_off(step as usize).into_iter();
        let Some(first) = after.next() else {
            return;
        };
        for stood in std::iter::once(&first).chain(after.as_slice()) {
            if let Some(of) = self.step_of.get_mut(stood.event as usize) {
                *of = NONE;
            }
        }
        drop(after);
        self.engine.back(first.mark);
        let at = first.at;
        let engine = &mut self.engine;
        (engine.record, engine.last, engine.owed_only) = (at.record, at.last, at.owed_only);
        (engine.returns, engine.counted) = (at.returns, at.counted);
        self.early = at.early;
        self.open = at.open;
        self.branches_ended.retain(|&(_, end, _, _)| end < step);
        engine.replay.paths.waited = None;
        self.ends.retain(|&(at, _, _, _)| at < step);
        self.entered_early.retain(|&(at, _, _)| at < step);
        self.pending.retain(|&(at, _)| at < step);
        self.waited = self.waited.filter(|&(at, _)| at < step);
        self.stopped = self.stopped.filter(|&at| at < step);
    }
}

impl SearchDriver {
    /// The records placed nowhere yet opened inside `within`.
    /// Whether the event at `at` stands on the path to where the driver
    /// stands, at `target`: read before it, and in no branch that ended
    /// of a `match` still open, nor in one whose path never got to its
    /// end. A claim stands where it was logged, before the `Part` the
    /// driver stands before (`Target::Before`). O(the branches ended).
    fn on_the_path(&self, at: u32, claim: bool, target: Target) -> bool {
        let Some(&step) = self.step_of.get(at as usize) else {
            return false;
        };
        if step == NONE || (claim && matches!(target, Target::Before(part) if at >= part)) {
            return false;
        }
        !self
            .branches_ended
            .iter()
            .any(|&(began, ended, of, returns)| {
                began <= step
                    && step < ended
                    && (!returns || self.open.iter().any(|&(open, _)| open == of))
            })
    }

    fn unplaced_in(&self, within: u32) -> impl Iterator<Item = (u32, bool)> + '_ {
        self.unplaced
            .iter()
            .filter(move |unplaced| unplaced.1 == within)
            .map(|&(record, _, erased)| (record, erased))
    }
}

impl<'s> Counting<'_, 's> {
    /// Brings the list of the records it reads unplaced up to the log:
    /// each placed nowhere yet, walked inside no part given up, and with
    /// an event or being written. A record comes onto the list where it
    /// is made, gets its first event or is written again, and leaves it
    /// where it is said, or left empty. All are looked at again after a
    /// cut, which may open a record again, and where a record was taken
    /// back and made again in its place. O(the list, the records and the
    /// events added since, and the records being written); O(the
    /// records) after a cut.
    fn unplaced_now(&self, driver: &mut SearchDriver, cut: bool) {
        let count = &self.count;
        let records = count.records().len() as u32;
        let read = |record: u32| {
            let erased = count.unplaced(record)?;
            let within = count.records()[record as usize].within;
            (!count.stands_nowhere(record)
                && (count.record_first(record).is_some() || count.being_written(record)))
            .then_some((record, within, erased))
        };
        // A record taken back since takes the last one seen with it, and
        // one made again in its place has another stamp.
        let remade =
            driver.seen > 1 && count.record_made(driver.seen - 1) != Some(driver.seen_made);
        let seen = if cut || records < driver.seen || remade {
            driver.unplaced.clear();
            1
        } else {
            driver
                .unplaced
                .retain(|&(record, _, _)| read(record).is_some());
            driver.seen
        };
        let mut looked = driver.unplaced.len() as u32;
        // A record seen before comes on where it got its first event or
        // is written again; the list keeps the order of the records.
        let written = (seen > 1)
            .then(|| count.first_written_since(driver.read))
            .into_iter()
            .flatten();
        for record in written.chain(count.writing().iter().copied()) {
            looked += 1;
            if (1..seen).contains(&record)
                && let Some(unplaced) = read(record)
                && let Err(at) = driver
                    .unplaced
                    .binary_search_by_key(&record, |&(record, _, _)| record)
            {
                driver.unplaced.insert(at, unplaced);
            }
        }
        for record in seen..records {
            looked += 1;
            driver.unplaced.extend(read(record));
        }
        driver.looked = looked;
        driver.seen = records;
        driver.seen_made = count.record_made(records - 1).unwrap_or(0);
    }

    /// What the driver says of a question asked where the search stands:
    /// at `standing`, the `Part` of a part walked later, or else where the
    /// walk stands. Reads the log first (`stand`).
    pub(crate) fn driver_says(&mut self, question: Question<'_>, standing: Option<u32>) -> Said {
        let read = self.driver_read(standing, |_, driver, _| {
            let engine = &driver.engine;
            let (paths, uses) = (&engine.replay.paths, &engine.replay.uses);
            match question {
                Question::Spent {
                    local,
                    path,
                    whole,
                    before,
                } => {
                    let before = before.and_then(|before| uses.born(paths, before));
                    let spent = uses.spent_by(paths, (local, path), (whole, before), |_| true);
                    Asked::Spent {
                        whole,
                        before: None,
                        spent,
                    }
                }
                Question::Opened { local, path } => {
                    Asked::Opened(uses.opened_into(paths, local, path))
                }
                Question::Bound { local } => Asked::Bound(paths.of_local.contains_key(&local)),
            }
        });
        let (asked, waited, past_open) = match read {
            Read::Stood(asked, waited, past_open) => (Some(asked), waited, past_open),
            Read::Short(waited, past_open) => (None, waited, past_open),
        };
        Said {
            asked,
            waited,
            past_open,
        }
    }

    /// Whether the event at `at` stands on the path to where the search
    /// stands, as the driver reads it (`SearchDriver::on_the_path`); none
    /// where it does not stand there.
    pub(crate) fn driver_on_the_path(
        &mut self,
        at: u32,
        claim: bool,
        standing: Option<u32>,
    ) -> Option<bool> {
        match self.driver_read(standing, |_, driver, target| {
            driver.on_the_path(at, claim, target)
        }) {
            Read::Stood(on, _, _) => Some(on),
            Read::Short(..) => None,
        }
    }

    /// Where the driver bound a local where the walk writes: the tick of
    /// its binding and the event, none where it is not bound; none at all
    /// where the driver does not stand there.
    pub(crate) fn driver_bound_at(&mut self, local: Local) -> Option<Option<(u32, u32)>> {
        match self.driver_read(None, |_, driver, _| {
            let engine = &driver.engine;
            let (paths, uses) = (&engine.replay.paths, &engine.replay.uses);
            let binder = *paths.of_local.get(&local)?;
            Some((
                uses.born(paths, local)?,
                paths.binders[binder as usize].event,
            ))
        }) {
            Read::Stood(bound, _, _) => Some(bound),
            Read::Short(..) => None,
        }
    }

    /// Brings the driver to where the search stands, before the `Part` at
    /// `standing` or at the end of the record being written, and reads
    /// `answer` of it there.
    fn driver_read<T>(
        &mut self,
        standing: Option<u32>,
        answer: impl FnOnce(&Self, &SearchDriver, Target) -> T,
    ) -> Read<T> {
        let mut driver = self
            .count
            .replayed_mut()
            .search
            .take()
            .unwrap_or_else(|| Box::new(SearchDriver::new()));
        let target = match standing {
            Some(at) => Target::Before(at),
            None => Target::EndOf(self.count.record_writing()),
        };
        let read_before = driver.events;
        let reached = self.stand(&mut driver, target);
        if crate::paths::index::prints() {
            eprintln!(
                "ACCOUNT44 D {} {} {} {} {} {} {} {}",
                driver.events - read_before,
                driver.unplaced.len(),
                driver.steps.len(),
                driver.early.len(),
                driver.ends.len(),
                driver.looked,
                driver.branches_ended.len(),
                driver.engine.returns.len()
            );
        }
        // The records around where the walk writes are open as it writes:
        // a record read past is one of a part walked later, or apart.
        let mut around = Vec::new();
        let mut writing = Some(self.count.record_writing());
        while let Some(record) = writing {
            around.push(record);
            writing = self.count.record_within(record);
        }
        let waited = driver.waited.is_some();
        let past_open =
            driver.ends.iter().any(|end| !around.contains(&end.1)) || !driver.pending.is_empty();
        let read = match reached {
            true => Read::Stood(answer(self, &driver, target), waited, past_open),
            false => Read::Short(waited, past_open),
        };
        self.count.replayed_mut().search = Some(driver);
        read
    }

    /// Brings the driver to where the search stands: before the `Part`
    /// at `standing`, or the end of what it can read. Whether it got
    /// there.
    fn stand(&mut self, driver: &mut SearchDriver, target: Target) -> bool {
        let length = self.count.log_length();
        let kept = match driver.read {
            0 => 0,
            read => self.count.log_kept_through(driver.stamp).min(read),
        };
        self.unplaced_now(driver, kept < driver.read);
        let mut back = driver.steps.len() as u32;
        let mut reason = "";
        let mut earliest = |step: u32, why: &'static str| {
            if step < back {
                back = step;
                reason = why;
            }
        };
        for event in kept..driver.read {
            if let Some(&step) = driver.step_of.get(event as usize)
                && step != NONE
            {
                earliest(step, "cut");
            }
        }
        for &(step, record, last, unplaced) in &driver.ends {
            if self
                .count
                .records()
                .get(record as usize)
                .map(|record| record.last)
                != Some(last)
                || driver.unplaced_in(record).count() as u32 != unplaced
            {
                earliest(step, "take-up");
            }
        }
        for &(step, event) in &driver.pending {
            if !self
                .count
                .events()
                .get(event as usize)
                .is_some_and(|event| matches!(event, Event::Nothing | Event::Holding))
            {
                earliest(step, "subject");
            }
        }
        for &(step, record, made) in &driver.entered_early {
            if !driver.unplaced.iter().any(|unplaced| unplaced.0 == record)
                || self.count.record_made(record) != Some(made)
            {
                earliest(step, "placed");
            }
        }
        if let Some(step) = driver.stopped {
            earliest(step, "stopped");
        }
        // What a cut took back goes first: a class asked again reads
        // values a checkpoint may have taken back with its events.
        if (back as usize) < driver.steps.len() {
            if crate::paths::index::prints() {
                let events = driver.steps[back as usize..]
                    .iter()
                    .filter(|stood| stood.event != NONE)
                    .count();
                eprintln!(
                    "ACCOUNT44 B {reason} {} {events}",
                    driver.steps.len() as u32 - back
                );
            }
            driver.go_back(back);
        }
        let mut back = driver.steps.len() as u32;
        let mut reason = "";
        let mut earliest = |step: u32, why: &'static str| {
            if step < back {
                back = step;
                reason = why;
            }
        };
        if let Some((step, waited)) = driver.waited
            && self.found(waited)
        {
            earliest(step, "waited");
        }
        match target {
            Target::Before(at) => {
                if let Some(&step) = driver.step_of.get(at as usize)
                    && step != NONE
                {
                    earliest(step, "before part");
                }
            }
            Target::EndOf(record) => {
                if let Some(&(step, _, _, _)) = driver.ends.iter().rfind(|end| end.1 == record) {
                    earliest(step, "end of writing");
                }
            }
        }
        if (back as usize) < driver.steps.len() {
            if crate::paths::index::prints() {
                let events = driver.steps[back as usize..]
                    .iter()
                    .filter(|stood| stood.event != NONE)
                    .count();
                eprintln!(
                    "ACCOUNT44 B {reason} {} {events}",
                    driver.steps.len() as u32 - back
                );
            }
            driver.go_back(back);
        }
        driver.stopped = None;
        driver.step_of.resize(length as usize, NONE);
        let reached = self.read_on(driver, target);
        driver.read = length;
        driver.stamp = length
            .checked_sub(1)
            .map_or(0, |last| self.count.log_stamp(last));
        reached
    }

    /// Whether a class that waited is found now, asked aside as the
    /// index asks the end of a binding (`binding_ends_logged`).
    fn found(&mut self, waited: Waited) -> bool {
        if let Waited::Bound { event } = waited {
            return self.binding_ends_logged(event).is_some();
        }
        if let Waited::Unknown(unknown) = waited {
            return match self.entries.row(unknown) {
                luminus_rules_block_in_work::entries::Entry::Kind { last } => last,
                luminus_rules_block_in_work::entries::Entry::Of { .. }
                | luminus_rules_block_in_work::entries::Entry::GivenUp => {
                    !self.writer.is_unsolved(unknown)
                }
            };
        }
        let met = self.machine.region().met_mark();
        let answered = self.levels_asked(|check| {
            check.answered(|check| match waited {
                Waited::Held {
                    in_tracked,
                    enclosing,
                    type_,
                    mark,
                    to,
                } => check
                    .held_standing(in_tracked, enclosing, type_, mark, to)
                    .map(|_| ()),
                Waited::Constant { type_, computes } => {
                    check.computes_of(type_, computes).map(|_| ())
                }
                Waited::Result { standing } => check.held_at(standing).map(|_| ()),
                Waited::Kind { kind } => check.kind_value(kind).map(|_| ()),
                Waited::Class {
                    mark,
                    type_,
                    inside,
                } => check.converting().held(mark, type_, inside).map(|_| ()),
                Waited::Bound { .. } | Waited::Unknown(_) => Ok(()),
            })
        });
        self.machine.values().unmet(met);
        matches!(answered, Answered::Final(found) if !matches!(found, Err(Refusal::Stuck(_))))
    }

    /// Reads the log in placement order from where the driver stands, as
    /// `run_engine` does, past the end of a record still open: to the
    /// target, or as far as it goes. Whether it got to the target. The walk's refinements are in
    /// force again after, and no fault it found is kept.
    fn read_on(&mut self, driver: &mut SearchDriver, target: Target) -> bool {
        let events = self.count.take_events();
        let faults = luminus_structures::Part::mark(self.count.faults_mut());
        let met = self.machine.region().met_mark();
        let read = self.levels_asked(|check| {
            check.answered(|check| check.read_events(driver, &events, target))
        });
        let reached = match read {
            Answered::Final(reached) | Answered::NotFinal(reached) => reached,
        };
        self.machine.values().unmet(met);
        luminus_structures::Part::back(self.count.faults_mut(), faults);
        self.count.restore_events(events);
        reached
    }

    fn read_events(&mut self, driver: &mut SearchDriver, events: &[Event], target: Target) -> bool {
        loop {
            let engine = &mut driver.engine;
            let at = match engine.last {
                NONE => self.count.records()[engine.record as usize].first,
                last => self.count.next()[last as usize],
            };
            if at == NONE {
                let (record, last) = (engine.record, engine.last);
                // A record placed nowhere yet is read at the end of the
                // one it was opened inside, where the final run places one
                // early, and before a question asked at that end.
                let unplaced = driver.unplaced_in(record).count() as u32;
                let early = driver
                    .unplaced_in(record)
                    .find(|(early, _)| !driver.early.contains(early));
                let mut pushed = None;
                let here = (record, last, unplaced);
                let stood = driver
                    .ends
                    .last()
                    .is_some_and(|&(step, record, last, unplaced)| {
                        step as usize + 1 == driver.steps.len() && (record, last, unplaced) == here
                    });
                if self.count.records()[record as usize].open && !stood {
                    let step = driver.step(NONE);
                    driver.ends.push((step, record, last, unplaced));
                    pushed = Some(step);
                }
                if early.is_none() && target == Target::EndOf(record) {
                    return true;
                }
                if let Some((early, erased)) = early {
                    let step = driver.step(NONE);
                    driver.entered_early.push((
                        step,
                        early,
                        self.count.record_made(early).unwrap_or(0),
                    ));
                    driver.early.push(early);
                    let engine = &mut driver.engine;
                    engine.returns.push((record, last, engine.owed_only));
                    engine.record = early;
                    engine.last = NONE;
                    engine.owed_only |= erased;
                    continue;
                }
                let engine = &mut driver.engine;
                match engine.returns.pop() {
                    Some((record, last, owed)) => {
                        (engine.record, engine.last, engine.owed_only) = (record, last, owed);
                        continue;
                    }
                    None => {
                        if let Some(step) = pushed {
                            driver.go_back(step);
                        }
                        return false;
                    }
                }
            }
            if target == Target::Before(at) {
                return true;
            }
            let step = driver.step(at);
            driver.events += 1;
            let engine = &mut driver.engine;
            engine.last = at;
            let index = at as usize;
            if let Event::Part { record, erased } = events[index] {
                engine.returns.push((engine.record, at, engine.owed_only));
                engine.record = record;
                engine.last = NONE;
                engine.owed_only |= erased;
                continue;
            }
            if matches!(events[index], Event::Nothing | Event::Holding) {
                driver.pending.push((step, at));
                continue;
            }
            // What a look and an obligation say is the final run's.
            if matches!(events[index], Event::Oblige(..) | Event::Look { .. }) {
                continue;
            }
            if engine.owed_only
                && let Event::Function {
                    kind, erased: true, ..
                } = events[index]
                && matches!(self.kind_value(kind), Ok(Kind::Tracked))
            {
                let engine = &mut driver.engine;
                engine
                    .counted
                    .push(engine.replay.paths.functions.len() as u32);
                engine.owed_only = false;
            }
            let engine = &mut driver.engine;
            if engine.owed_only {
                continue;
            }
            let event = &events[index];
            if matches!(event, Event::Branches) {
                driver.open.push((step, step));
            } else if matches!(event, Event::Branch)
                && let Some(innermost) = driver.open.last_mut()
            {
                innermost.1 = step;
            } else if matches!(event, Event::EndBranch { .. })
                && let Some(&(of, began)) = driver.open.last()
            {
                let returns = !engine.replay.paths.never_returns();
                driver.branches_ended.push((began, step, of, returns));
            } else if matches!(event, Event::EndBranches) {
                driver.open.pop();
            }
            let engine = &mut driver.engine;
            let outcome = self.replay(&mut engine.replay, events, index);
            match outcome {
                Ok(()) => {
                    if matches!(events[index], Event::EndFunction { .. })
                        && engine.counted.last().copied()
                            == Some(engine.replay.paths.functions.len() as u32)
                    {
                        engine.counted.pop();
                        engine.owed_only = true;
                    }
                    let waited = engine.replay.paths.waited.take();
                    let unknown = engine.replay.uses.waited.take().map(Waited::Unknown);
                    if let Some(waited) = waited.or(unknown)
                        && driver.waited.is_none()
                    {
                        driver.waited = Some((step, waited));
                    }
                }
                Err(_) => {
                    // Taken back, and read again at the next question.
                    driver.go_back(step);
                    driver.stopped = Some(step);
                    return false;
                }
            }
        }
    }
}
