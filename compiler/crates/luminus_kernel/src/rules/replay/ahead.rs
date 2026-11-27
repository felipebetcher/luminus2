//! What a search reads of the count: the engine read ahead of where it
//! stopped, to where the search stands.
//!
//! **One account of what is spent.** The engine reads a statement once
//! it is finished (`Check::count_finished`), and a search runs inside
//! the statement in work. So the search asks the engine itself: the
//! engine reads on from where it stopped, with the count of uses alone,
//! to the point the search stands at, and the search reads the slot of
//! the path it asks, and of each whole it is a part of
//! (`Uses::used_on_the_way`). The joins of the branches, the refinements, a field a
//! pattern bound and a record a pattern opened are the count's own, so
//! the search cannot answer what the count would not.
//!
//! **What may still change is taken back.** The log ahead of the engine
//! is not finished. What is written later changes what was read, and
//! the reading keeps a point where it read each, to come back to:
//!
//! - a subject not taken yet (`Check::subject`): its position is
//!   written once its rule knows it, and is read as none until then;
//! - a constant standing, whose value and type its walk writes at its
//!   end (`constant_ends`);
//! - a record being written that nothing placed yet: it is read at the
//!   end of the record it was opened inside, as `place_early` places
//!   it, and where it is placed elsewhere, or given up, it was read
//!   where it does not stand;
//! - a part that waits to be taken up (`Later`): it is read as it
//!   stands, with no event, and once it is taken up it is read again;
//! - a part its step holds while it waits, walked where its rule asked
//!   it and placed by nothing yet, as the value of the end of a branch
//!   whose ends meet: it is read where the step stands, as the step
//!   taken up places it, and read again where it is placed.
//!
//! Before each reading, each point is checked in order (O(the points)),
//! and the reading comes back to the first that changed, through the
//! trail of each structure of the engine (`trail.rs`). An attempt given
//! up after a reading takes the reading back whole, since it may stand
//! under a refinement the attempt made; so does the engine's own run,
//! which reads for every analysis.
//!
//! **Where it waits.** A class or a kind that waits on an unknown stops
//! the reading at that event, taken back to before it, and the search
//! waits on that unknown: no answer follows what an unknown still open
//! decides. A class waits only where something reads it: a position
//! whose class waits is read as one that waits (`At::Waits`), and what
//! stands inside it is read on, up to a use of a value used once there,
//! or a part whose own place reads that class, which ask it again.
//!
//! **What it does not wait on.** A part that waits to be taken up holds
//! no event yet, and the reading goes on past it: what it will use is
//! not known before it is walked. Most such parts are the end of a
//! branch, or an exit of a loop, kept until their `match` or loop is
//! walked (`meetings.rs`), after which a search in the same statement
//! asks; waiting there would leave that search unanswered where its
//! statement ends. The count of the finished statement checks each
//! answer given this way (`Answered`).
//!
//! A part walked apart and done, which its rule has not taken yet, is
//! not read either: its place is not known. Its uses count where it is
//! taken, and a point read past it is taken back there.
//!
//! Time: each event is read once ahead, beside what a point taken back
//! reads again; a question costs what was logged since the last one,
//! and the fields of its path; a part that waits is passed in O(the
//! records opened before it in the record it stands in), to find the
//! parts its step holds. Space: the trail of what was read ahead,
//! and a point for each subject, constant, record and part above.

use super::uses::UsesMark;
use super::{Cursor, Engine, PathsMark, Step};
use crate::rules::check::Check;
use crate::rules::count::{Event, NONE, Spot};
use crate::rules::run::{Refusal, Run};
use crate::rules::value::{Local, Refinement};

/// The engine read ahead of where it stopped.
pub(crate) struct Ahead<U> {
    at: Cursor<U>,
    /// Where it read what may still change, in the order it read them.
    points: Vec<Point<U>>,
    /// The records it went into before they were placed, each with its
    /// point: those it reads once.
    entered: Vec<(u32, usize)>,
    /// The structures as they stood where it began: where it is taken
    /// back whole.
    base: Mark<U>,
    /// Whether the rules refused what it read: the engine's own run
    /// refuses the member there, and it reads no further.
    refused: bool,
}

/// A point the reading may come back to: what it read there, and the
/// engine as it stood before.
struct Point<U> {
    read: Read,
    mark: Mark<U>,
}

/// What a reading read that may still change.
#[derive(Clone, Copy)]
enum Read {
    /// A subject not taken yet, at this event.
    Subject(u32),
    /// A constant standing whose walk has not ended, at this event.
    Constant(u32),
    /// A record nothing placed yet, read after the event `after` of the
    /// record `within` (`NONE` for its start).
    Entered {
        record: u32,
        within: u32,
        after: u32,
    },
    /// A record that waits to be taken up, gone past while it held no
    /// event.
    Passed(u32),
}

/// The engine as it stood: its structures and its cursor.
#[derive(Clone, Copy)]
struct Mark<U> {
    paths: PathsMark,
    uses: UsesMark,
    record: u32,
    last: u32,
    owed_only: bool,
    returns: usize,
    refined: Option<Refinement<U>>,
}

/// Where a reading is to stop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Until {
    /// Where the walk stands: the end of the record being written.
    Here,
    /// Where a part walked later stands: the start of its record.
    Later(u32),
}

impl<U: Copy + Eq + std::hash::Hash> Engine<U> {
    fn mark(&self, at: &Cursor<U>) -> Mark<U> {
        Mark {
            paths: self.replay.paths.mark(),
            uses: self.replay.uses.mark(),
            record: at.record,
            last: at.last,
            owed_only: at.owed_only,
            returns: at.returns.mark(),
            refined: at.refined,
        }
    }

    /// Takes the structures and a cursor back to a mark.
    fn back_to(&mut self, at: &mut Cursor<U>, mark: Mark<U>) {
        self.replay.paths.back(mark.paths);
        self.replay.uses.back(mark.uses);
        at.returns.back(mark.returns);
        (at.record, at.last, at.owed_only, at.refined) =
            (mark.record, mark.last, mark.owed_only, mark.refined);
    }

    /// Takes back all that was read ahead: the engine stands where it
    /// stopped, and keeps no change. O(what was read ahead).
    pub(crate) fn drop_ahead(&mut self) {
        let Some(ahead) = self.ahead.take() else {
            return;
        };
        self.replay.paths.back(ahead.base.paths);
        self.replay.uses.back(ahead.base.uses);
        self.replay.paths.keep(false);
        self.replay.uses.keep(false);
        self.replay.ahead = false;
    }

    /// Keeps a point the reading may come back to.
    fn point(&mut self, read: Read, mark: Mark<U>) {
        if let Some(ahead) = &mut self.ahead {
            if let Read::Entered { record, .. } = read {
                ahead.entered.push((record, ahead.points.len()));
            }
            ahead.points.push(Point { read, mark });
        }
    }

    /// Whether the reading went into a record before it was placed.
    /// O(the records being written).
    fn entered(&self, record: u32) -> bool {
        self.ahead
            .as_ref()
            .is_some_and(|ahead| ahead.entered.iter().any(|&(inner, _)| inner == record))
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Reads the log ahead of where the engine stopped, to `until`, with
    /// the count of uses alone, and answers where the path to there used
    /// the slot of `local` at `path`, or a whole it is a part of. None
    /// where it used neither.
    ///
    /// # Errors
    ///
    /// The unknown a class the reading reads waits on: an answer there
    /// would follow what that unknown decides.
    pub(crate) fn used_ahead(
        &mut self,
        until: Until,
        local: Local<R::Unknown>,
        path: &[u32],
    ) -> Result<Option<Spot>, Refusal<R::Unknown>> {
        let mut engine = self
            .count
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        let read = self.read_ahead(&mut engine, until);
        let answer = read.and_then(|()| {
            // The path is read through the refinements the reading
            // stands under, as the engine resolves a use there.
            let refined = self.state.region.refined();
            let standing = engine
                .ahead
                .as_ref()
                .map_or(engine.at.refined, |ahead| ahead.at.refined);
            self.state.region.restore(standing);
            let resolved = self.refined_through(local, path);
            self.state.region.restore(refined);
            let (local, taken) = resolved?;
            Ok(engine
                .replay
                .paths
                .of_local
                .get(&local)
                .and_then(|&binder| engine.replay.uses.used_on_the_way(binder, &path[taken..])))
        });
        self.count.engine = Some(engine);
        answer
    }

    /// Reads the log ahead of where the engine stopped, to `until`, and
    /// answers how far along `path` of `local` the first record a pattern
    /// opened into names stands (`Uses::opened_on_the_way`).
    ///
    /// # Errors
    ///
    /// The unknown a class the reading reads waits on.
    pub(crate) fn opened_ahead(
        &mut self,
        until: Until,
        local: Local<R::Unknown>,
        path: &[u32],
    ) -> Result<Option<usize>, Refusal<R::Unknown>> {
        let mut engine = self
            .count
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        let read = self.read_ahead(&mut engine, until);
        let answer = read.map(|()| {
            engine
                .replay
                .paths
                .of_local
                .get(&local)
                .and_then(|&binder| engine.replay.uses.opened_on_the_way(binder, path))
        });
        self.count.engine = Some(engine);
        answer
    }

    /// Brings the reading ahead to `until`, from where the last one
    /// stopped, after it is taken back to the first point that changed.
    fn read_ahead(
        &mut self,
        engine: &mut Engine<R::Unknown>,
        until: Until,
    ) -> Result<(), Refusal<R::Unknown>> {
        if engine.ended {
            return Ok(());
        }
        self.count.readings += 1;
        let mut at = match engine.ahead.take() {
            Some(ahead) => {
                engine.ahead = Some(Ahead {
                    at: Cursor::new(),
                    ..ahead
                });
                ahead.at
            }
            None => {
                engine.replay.paths.keep(true);
                engine.replay.uses.keep(true);
                engine.replay.ahead = true;
                let mut at = engine.at.copy();
                at.returns.keep(true);
                let base = engine.mark(&at);
                engine.ahead = Some(Ahead {
                    at: Cursor::new(),
                    points: Vec::new(),
                    entered: Vec::new(),
                    base,
                    refused: false,
                });
                at
            }
        };
        self.changed_points(engine, &mut at);
        let events = std::mem::take(&mut self.count.events);
        let place = self.count.place;
        let faults = self.count.faults.len();
        let refined = self.state.region.refined();
        self.state.region.restore(at.refined);
        let refused = engine.ahead.as_ref().is_some_and(|ahead| ahead.refused);
        let stopped = if refused {
            Ok(())
        } else {
            self.read_on(engine, &mut at, &events, until)
        };
        at.refined = self.state.region.refined();
        self.state.region.restore(refined);
        self.count.place = place;
        self.count.faults.truncate(faults);
        self.count.events = events;
        if let Some(ahead) = &mut engine.ahead {
            ahead.at = at;
        }
        stopped
    }

    /// Takes the reading back to the first point that changed since it
    /// was read. O(the points).
    fn changed_points(&self, engine: &mut Engine<R::Unknown>, at: &mut Cursor<R::Unknown>) {
        let Some(ahead) = &mut engine.ahead else {
            return;
        };
        let count = &self.count;
        let changed = ahead.points.iter().position(|point| match point.read {
            Read::Subject(event) => !matches!(count.events[event as usize], Event::Nothing),
            Read::Constant(event) => !matches!(
                count.events[event as usize],
                Event::EnterConstant { value: None, .. }
            ),
            Read::Entered {
                record,
                within,
                after,
            } => match count.placed_at(record) {
                Some(part) => {
                    count.owner[part as usize] != within || count.before[part as usize] != after
                }
                None => count.said(record) || count.records[within as usize].last != after,
            },
            Read::Passed(record) => {
                let record = count.records[record as usize];
                !record.open || record.first != NONE
            }
        });
        let Some(changed) = changed else {
            return;
        };
        let mark = ahead.points[changed].mark;
        ahead.points.truncate(changed);
        ahead.entered.retain(|&(_, point)| point < changed);
        ahead.refused = false;
        engine.back_to(at, mark);
    }

    /// Reads on to `until`. A refusal of the rules stops the reading for
    /// good: the engine's own run refuses the member there.
    fn read_on(
        &mut self,
        engine: &mut Engine<R::Unknown>,
        at: &mut Cursor<R::Unknown>,
        events: &[Event<R::Unknown>],
        until: Until,
    ) -> Result<(), Refusal<R::Unknown>> {
        loop {
            let before = engine.mark(at);
            let index = match at.step(&self.count, events, false) {
                Step::End => return Ok(()),
                Step::Open(record) => {
                    if until == Until::Later(record) {
                        return Ok(());
                    }
                    // A record being written inside it, which nothing
                    // placed yet, stands at its end.
                    if let Some(inner) = self.unplaced_inside(engine, record) {
                        let after = at.last;
                        let erased = self.count.records[inner as usize].erased;
                        at.enter(after, inner, erased);
                        engine.point(
                            Read::Entered {
                                record: inner,
                                within: record,
                                after,
                            },
                            before,
                        );
                        continue;
                    }
                    if record == 0 || self.count.writing.contains(&record) {
                        return Ok(());
                    }
                    // A part its step holds while it waits, walked and
                    // placed by nothing yet, is read where the step
                    // stands, as the step taken up places it.
                    if let Some(held) = self.held_by(engine, record) {
                        let within = self.count.records[record as usize].within;
                        let after = self.count.placed_at(record).unwrap_or(NONE);
                        let erased = self.count.records[held as usize].erased;
                        at.enter(at.last, held, erased);
                        engine.point(
                            Read::Entered {
                                record: held,
                                within,
                                after,
                            },
                            before,
                        );
                        continue;
                    }
                    // A part that waits to be taken up, read as it
                    // stands.
                    engine.point(Read::Passed(record), before);
                    at.leave();
                    continue;
                }
                Step::Part {
                    at: part,
                    record,
                    erased,
                } => {
                    // A record read where it was written, before it was
                    // placed, is read once.
                    if !engine.entered(record) {
                        at.enter(part, record, erased);
                    }
                    continue;
                }
                Step::Event(index) => index,
            };
            // What is read for what it owes alone owes nothing here.
            if at.owed_only || matches!(events[index], Event::Oblige(..)) {
                continue;
            }
            match self.replay(&mut engine.replay, events, index) {
                Ok(()) => {}
                Err(Refusal::Stuck(unknown)) => {
                    // The event is taken back: the reading stops before
                    // it.
                    engine.back_to(at, before);
                    return Err(Refusal::Stuck(unknown));
                }
                Err(Refusal::Wrong(_) | Refusal::Differs(..)) => {
                    engine.back_to(at, before);
                    if let Some(ahead) = &mut engine.ahead {
                        ahead.refused = true;
                    }
                    return Ok(());
                }
            }
            match events[index] {
                Event::Nothing => engine.point(Read::Subject(index as u32), before),
                Event::EnterConstant { value: None, .. } => {
                    engine.point(Read::Constant(index as u32), before);
                }
                _ => {}
            }
        }
    }

    /// The first part walked where its rule asked it, opened inside the
    /// record a part that waits to be taken up stands in, before it, that
    /// nothing placed and the reading did not go into: the step that
    /// waits holds it, and places it once taken up. O(the records opened
    /// between the two).
    fn held_by(&self, engine: &Engine<R::Unknown>, later: u32) -> Option<u32> {
        let within = self.count.records[later as usize].within;
        (within + 1..later).find(|&inner| self.walked_unplaced(engine, within, inner))
    }

    /// Whether a record is a part walked where its rule asked it inside
    /// `within`, done, holding events, that nothing placed and the
    /// reading did not go into.
    fn walked_unplaced(&self, engine: &Engine<R::Unknown>, within: u32, inner: u32) -> bool {
        let record = &self.count.records[inner as usize];
        record.within == within
            && !record.open
            && record.where_asked
            && record.first != NONE
            && !self.count.said(inner)
            && !engine.entered(inner)
    }

    /// The first record being written, opened inside `record`, that
    /// nothing placed and the reading did not go into. O(the records
    /// being written).
    fn unplaced_inside(&self, engine: &Engine<R::Unknown>, record: u32) -> Option<u32> {
        let records = &self.count.records;
        self.count.writing.iter().copied().find(|&inner| {
            inner != record
                && records[inner as usize].within == record
                && !self.count.said(inner)
                && !engine.entered(inner)
        })
    }
}
