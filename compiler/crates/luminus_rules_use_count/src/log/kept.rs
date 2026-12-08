//! What makes, lends, marks and takes back what the count keeps
//! (`CountKept`): the records of the log, a part placed early or nowhere,
//! the parts lent to the replay and the analyses, and the mark of the
//! log, which grows with the member by its length and nests by a copy.
//!
//! Time: O(1) for each method but those that say their own; a mark is
//! O(the depth of the walk), and coming back to one O(what was logged
//! since). Space: none beside what the count keeps.

use super::*;

/// What the count keeps lends its parts and its log to the modules
/// that read them: a read of the log is a slice, and every write is a
/// method of the part it writes. O(1) each.
impl CountKept {
    /// The events of the log, numbered in the order logged.
    pub(crate) fn events(&self) -> &[Event] {
        &self.events
    }

    /// The events of the log, taken for the replay to read while it
    /// writes the rest of what the count keeps; given back after
    /// (`restore_events`), the replay logging none.
    pub(crate) fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }

    /// Gives back the events the replay took.
    pub(crate) fn restore_events(&mut self, events: Vec<Event>) {
        self.events = events;
    }

    /// The stamp of each event.
    pub(crate) fn stamps(&self) -> &[u32] {
        &self.stamps
    }

    /// For each event, the next of its record.
    pub(crate) fn next(&self) -> &[u32] {
        &self.next
    }

    /// For each event, its record.
    pub(crate) fn owner(&self) -> &[u32] {
        &self.owner
    }

    /// The records of the log, the member's first.
    pub(crate) fn records(&self) -> &[Record] {
        &self.records
    }

    /// The records being written, innermost last.
    pub(crate) fn writing(&self) -> &[u32] {
        &self.writing
    }

    /// The members not decided yet that a call or a mention leaned on.
    pub(crate) fn leans(&self) -> &[Leaned] {
        &self.leans
    }

    /// The tokens each look takes.
    pub(crate) fn looked(&self) -> &[Value] {
        &self.looked
    }

    /// Whether the driver gave a rule what stands in another place, or a
    /// walk taken up gave what no rule was told: the replay refuses it.
    pub(crate) fn misplaced(&self) -> bool {
        self.misplaced || self.walks_unsaid > 0
    }

    /// Whether a statement was written in front of one where something
    /// is counted from where nothing is.
    pub(crate) fn front_out_of_place(&self) -> bool {
        self.front_out_of_place
    }

    /// What the lambdas of the member captured, taken to judge.
    pub(crate) fn take_captures(&mut self) -> Vec<Capture> {
        std::mem::take(&mut self.captures)
    }

    /// Owes an obligation of a class asked again when the block ends.
    pub(crate) fn owe(&mut self, obligation: Obligation, place: Spot) {
        self.owed.push((obligation, place));
    }

    /// What the walk and the replay refuse (`faults.rs`).
    pub(crate) fn faults(&self) -> &crate::faults::Faults {
        &self.faults
    }

    /// What the walk and the replay refuse, to say a fault.
    pub(crate) fn faults_mut(&mut self) -> &mut crate::faults::Faults {
        &mut self.faults
    }

    /// What the replays of the member leave (`replay.rs`).
    pub(crate) fn replayed_mut(&mut self) -> &mut crate::replay::Replayed {
        &mut self.replayed
    }

    /// The answers the search's choices rest on, for the replay to check
    /// (`paths/answers.rs`).
    pub(crate) fn answers(&self) -> &crate::paths::answers::Answers {
        &self.answers
    }

    /// The answers the search's choices rest on, to keep one more.
    pub(crate) fn answers_mut(&mut self) -> &mut crate::paths::answers::Answers {
        &mut self.answers
    }

    /// The answers kept at a point for the replay to check, of those
    /// that still stand. O(the answers × log of the events).
    pub(crate) fn answers_at(
        &self,
        point: crate::paths::answers::Point,
    ) -> Vec<crate::paths::answers::Answer> {
        self.answers
            .at_point(point)
            .iter()
            .filter(|answer| self.log_stands(answer.stamp))
            .cloned()
            .collect()
    }

    /// What the count keeps of the bodies it read (`memos.rs`).
    pub(crate) fn memos(&self) -> &CountMemos {
        &self.memos
    }

    /// What the count keeps of the bodies it read, to keep more.
    pub(crate) fn memos_mut(&mut self) -> &mut CountMemos {
        &mut self.memos
    }
}

impl CountKept {
    /// The innermost lambda open around what is typed now. O(1).
    pub(super) fn innermost_lambda(&self) -> Option<Lambda> {
        self.walk
            .lambda()
            .and_then(|number| self.lambdas.get(number as usize))
            .copied()
    }

    /// What the count keeps at the start of a check: nothing logged.
    #[must_use]
    pub fn new() -> Self {
        Self {
            events: Vec::new(),
            stamps: Vec::new(),
            stamped: 0,
            walk: position::WalkPosition::default(),
            faults: crate::faults::Faults::default(),
            fronts: Vec::new(),
            brackets: 0,
            definition: None,
            branch_fields: (0, 0),
            held: Set::default(),
            new_values: 0,
            sequences_holding: 0,
            undecided: Vec::new(),
            leans: Vec::new(),
            looked: Vec::new(),
            acted: 0,
            built_at: None,
            whole_around: Vec::new(),
            declaring: false,
            owed_kinds: Vec::new(),
            owed: Vec::new(),
            next: Vec::new(),
            before: Vec::new(),
            owner: Vec::new(),
            answers: crate::paths::answers::Answers::default(),
            records: vec![Record::MEMBER],
            writing: Vec::new(),
            nowhere: Vec::new(),
            closed: Vec::new(),
            misplaced: false,
            front_out_of_place: false,
            walks_unsaid: 0,
            taken_early: Vec::new(),
            replayed: crate::replay::Replayed::default(),
            lambdas: Vec::new(),
            entries_stood: Vec::new(),
            begans: 0,
            begun: Vec::new(),
            subjects: Vec::new(),
            captures: Vec::new(),
            statics_at_value: Vec::new(),
            memos: CountMemos::new(),
            leans_at: Vec::new(),
            replaced: false,
        }
    }

    /// Whether a part was walked and then dropped: a record that holds
    /// events, read nowhere it is placed, and walked inside no part
    /// given up. Its events would be counted nowhere while its term may
    /// stand in the block, a fault of whoever drives the rules, which the
    /// replay refuses (`Wrong::PartDropped`). Each record is opened after
    /// the one it was walked inside, so one pass in their order says
    /// which stand nowhere with what holds them. O(the records).
    pub(crate) fn part_dropped(&self) -> bool {
        let mut nowhere = vec![false; self.records.len()];
        for (index, record) in self.records.iter().enumerate().skip(1) {
            nowhere[index] = record.stands == Stands::Nowhere || nowhere[record.within as usize];
            if record.stands == Stands::Open && record.first != NONE && !nowhere[index] {
                return true;
            }
        }
        false
    }

    /// The `Part` event that places a record, where one does: a use in it
    /// stands where the part does, inside the subjects around that event
    /// (`spent`). O(1).
    pub(crate) fn placed_at(&self, record: u32) -> Option<u32> {
        match self.records[record as usize].stands {
            Stands::At(part) => Some(part),
            Stands::Open | Stands::Nowhere => None,
        }
    }

    /// Whether a record is said: placed, or placed nowhere. O(1).
    pub(crate) fn said(&self, record: u32) -> bool {
        self.records[record as usize].stands != Stands::Open
    }

    /// Logs an event at the end of the record being written: O(1).
    pub(crate) fn push(&mut self, event: Event) -> u32 {
        let record = self.writing.last().copied().unwrap_or(0);
        self.push_into(record, event)
    }

    /// Logs an event at the end of a record: O(1).
    fn push_into(&mut self, record: u32, event: Event) -> u32 {
        let index = self.events.len() as u32;
        self.events.push(event);
        self.stamped += 1;
        self.stamps.push(self.stamped);
        let last = self.records[record as usize].last;
        self.next.push(NONE);
        self.before.push(last);
        self.owner.push(record);
        match last {
            NONE => self.records[record as usize].first = index,
            last => self.next[last as usize] = index,
        }
        self.records[record as usize].last = index;
        index
    }

    /// A record of no event, which a `Part` places, opened inside the
    /// record being written. O(1).
    pub(super) fn new_record(&mut self, where_asked: bool) -> u32 {
        let within = self.writing.last().copied().unwrap_or(0);
        let after = self.records[within as usize].last;
        let erased = !self.walk.positions().counted();
        self.stamped += 1;
        self.records.push(Record::opened(
            within,
            after,
            where_asked,
            erased,
            self.stamped,
        ));
        self.records.len() as u32 - 1
    }

    /// Says that the walk of a record ended: no event comes to it. O(1).
    pub(super) fn close(&mut self, record: u32) {
        self.records[record as usize].open = false;
        self.closed.push(record);
    }

    /// Places each record being written at the end of the record it was
    /// opened inside, where each was walked where its rule asked it: the
    /// engine reads a statement finished inside them before they are
    /// taken. Their rules take them there, with nothing logged between,
    /// and one taken elsewhere is refused (`misplaced`).
    /// None is placed, and the answer is no, where one is a part a later
    /// rule places. O(the records being written).
    pub(crate) fn place_early(&mut self) -> bool {
        if !self
            .writing
            .iter()
            .all(|&record| self.records[record as usize].where_asked)
        {
            return false;
        }
        for at in 0..self.writing.len() {
            let record = self.writing[at];
            if self.records[record as usize].stands != Stands::Open {
                continue;
            }
            let within = self.records[record as usize].within;
            let erased = self.records[record as usize].erased;
            let part = self.push_into(within, Event::Part { record, erased });
            let placed = &mut self.records[record as usize];
            placed.stands = Stands::At(part);
            placed.early = true;
        }
        true
    }

    /// Whether a record is placed nowhere yet, and then whether nothing
    /// is counted where it was opened: the search's driver reads it at
    /// the end of the record it was opened inside, as it logs nothing
    /// (`replay/search.rs`). O(1).
    pub(crate) fn unplaced(&self, record: u32) -> Option<bool> {
        let record = self.records.get(record as usize)?;
        (record.stands == Stands::Open).then_some(record.erased)
    }

    /// Whether a record stands nowhere: itself, or a record it was walked
    /// inside, as in a part given up. O(the records around it).
    pub(crate) fn stands_nowhere(&self, mut record: u32) -> bool {
        loop {
            let Some(at) = self.records.get(record as usize) else {
                return true;
            };
            if at.stands == Stands::Nowhere {
                return true;
            }
            if record == 0 {
                return false;
            }
            record = at.within;
        }
    }

    /// Where a record placed nowhere yet stands in the record it was
    /// opened inside, where its rule asked it: after the event of it that
    /// was last when it opened, `NONE` before its first. None for a part a
    /// later rule places. O(1).
    pub(crate) fn stands_after(&self, record: u32) -> Option<u32> {
        let record = self.records.get(record as usize)?;
        record.where_asked.then_some(record.after)
    }

    /// The stamp of a record, none where there is no such record: one
    /// taken back and made again in its place has another. O(1).
    pub(crate) fn record_made(&self, record: u32) -> Option<u32> {
        self.records.get(record as usize).map(|record| record.made)
    }

    /// The records whose first event is at `from` or after, in the order
    /// of the log. O(the events since).
    pub(crate) fn first_written_since(&self, from: u32) -> impl Iterator<Item = u32> + '_ {
        (from..self.events.len() as u32).filter_map(|index| {
            let record = self.owner[index as usize];
            (self.records[record as usize].first == index).then_some(record)
        })
    }

    /// Whether a record is being written. O(the records being written).
    pub(crate) fn being_written(&self, record: u32) -> bool {
        self.writing.contains(&record)
    }

    /// Places a record at a `Part` event logged for it. O(1).
    pub(super) fn place(&mut self, record: u32, erased: bool) -> u32 {
        let part = self.push(Event::Part { record, erased });
        self.records[record as usize].stands = Stands::At(part);
        part
    }

    /// Forgets the log: its events and its records. O(1).
    pub(crate) fn clear_log(&mut self) {
        self.events.clear();
        self.statics_at_value.clear();
        self.stamps.clear();
        self.next.clear();
        self.before.clear();
        self.owner.clear();
        self.records.clear();
        self.records.push(Record::MEMBER);
        self.writing.clear();
        self.nowhere.clear();
        self.closed.clear();
        self.misplaced = false;
        self.front_out_of_place = false;
        self.walks_unsaid = 0;
        self.subjects.clear();
        self.taken_early.clear();
        self.replayed.forget_engine();
    }

    /// Forgets what the walk kept beside the log, for the replay: the
    /// log is read once, and the positions, the uses and the calls not
    /// bound are the walk's.
    pub(crate) fn restart(&mut self) {
        self.walk.restart();
        self.new_values = 0;
        self.undecided.clear();
        self.lambdas.clear();
        self.begun.clear();
        self.entries_stood.clear();
    }

    /// The state of the count to come back to (`Typing::mark_whole`):
    /// what grows with the member by its length, and what nests by a
    /// copy, which is as deep as the walk.
    fn mark_log(&mut self) -> CountMark
    where
        Spot: Copy,
    {
        let Self {
            events,
            walk,
            faults,
            fronts,
            brackets,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            built_at,
            whole_around,
            declaring,
            owed_kinds,
            owed,
            stamps: _,
            // Never taken back, so a stamp names one event.
            stamped: _,
            next: _,
            before: _,
            owner: _,
            // Read against the stamps: an answer past a cut goes with it.
            answers: _,
            records,
            writing,
            nowhere,
            closed,
            misplaced,
            front_out_of_place,
            walks_unsaid,
            taken_early,
            replayed,
            lambdas,
            // A number is never made again.
            begans: _,
            // Marked beside the log (`CountKeptMark`).
            memos: _,
            leans_at: _,
            replaced: _,
            begun,
            subjects,
            captures,
            entries_stood,
            statics_at_value,
        } = self;
        let mut results = Vec::new();
        let mut at = walk.lambda();
        while let Some(open) = at.and_then(|number| lambdas.get(number as usize)) {
            results.push((at.unwrap_or_default(), open.result));
            at = open.around;
        }
        CountMark {
            events: events.len(),
            records: records.len(),
            nowhere: nowhere.len(),
            closed: closed.len(),
            misplaced: *misplaced,
            front_out_of_place: *front_out_of_place,
            walks_unsaid: *walks_unsaid,
            taken_early: taken_early.len(),
            writing: writing.clone(),
            walk: luminus_structures::Part::mark(walk),
            faults: luminus_structures::Part::mark(faults),
            fronts: fronts.clone(),
            brackets: *brackets,
            definition: *definition,
            branch_fields: *branch_fields,
            held: held.clone(),
            new_values: *new_values,
            sequences_holding: *sequences_holding,
            undecided: undecided.clone(),
            leans: leans.len(),
            looked: looked.len(),
            acted: *acted,
            built_at: *built_at,
            whole_around: whole_around.clone(),
            replayed: luminus_structures::Part::mark(replayed),
            declaring: *declaring,
            owed_kinds: owed_kinds.len(),
            owed: owed.len(),
            lambdas: lambdas.len(),
            begun: begun.clone(),
            subjects: subjects.clone(),
            statics_at_value: statics_at_value.len(),
            results,
            captures: captures.len(),
            entries_stood: entries_stood.len(),
        }
    }

    /// Comes back to a mark: O(the events logged since, and the depth
    /// of the walk), whatever ended the walk since, a refusal included,
    /// which leaves what was open as it stood.
    fn back_log(&mut self, mark: CountMark) {
        // The captures only grow while a mark is open, so those noted
        // since are its tail. The length of the log orders nothing: a
        // checker empties it as its statements are counted.
        self.captures.truncate(mark.captures);
        let written = mark.events as u32;
        self.records.truncate(mark.records);
        // A record older than the mark that was said since is open again:
        // O(the events and the records given up since).
        for event in &self.events[mark.events..] {
            if let &Event::Part { record, .. } = event
                && (record as usize) < mark.records
            {
                self.records[record as usize].stands = Stands::Open;
            }
        }
        for &record in &self.nowhere[mark.nowhere..] {
            if (record as usize) < mark.records {
                self.records[record as usize].stands = Stands::Open;
            }
        }
        self.nowhere.truncate(mark.nowhere);
        // A walk taken up since is open again, to be taken up again.
        for &record in &self.closed[mark.closed..] {
            if (record as usize) < mark.records {
                self.records[record as usize].open = true;
            }
        }
        self.closed.truncate(mark.closed);
        self.misplaced = mark.misplaced;
        self.front_out_of_place = mark.front_out_of_place;
        self.walks_unsaid = mark.walks_unsaid;
        for &record in &self.taken_early[mark.taken_early..] {
            if (record as usize) < mark.records {
                self.records[record as usize].early = true;
            }
        }
        self.taken_early.truncate(mark.taken_early);
        // A record older than the mark ends at its last event before it:
        // O(the events logged since), each record walked back once.
        for index in (mark.events..self.events.len()).rev() {
            let record = self.owner[index] as usize;
            if record < mark.records && self.records[record].last as usize == index {
                let mut last = self.before[index];
                while last != NONE && last >= written {
                    last = self.before[last as usize];
                }
                match last {
                    NONE => {
                        self.records[record].first = NONE;
                        self.records[record].last = NONE;
                    }
                    last => {
                        self.next[last as usize] = NONE;
                        self.records[record].last = last;
                    }
                }
            }
        }
        self.stamps.truncate(mark.events);
        self.next.truncate(mark.events);
        self.before.truncate(mark.events);
        self.owner.truncate(mark.events);
        self.writing = mark.writing;
        let CountMark {
            events,
            records: _,
            nowhere: _,
            closed: _,
            misplaced: _,
            front_out_of_place: _,
            walks_unsaid: _,
            taken_early: _,
            writing: _,
            walk,
            faults,
            fronts,
            brackets,
            definition,
            branch_fields,
            held,
            new_values,
            sequences_holding,
            undecided,
            leans,
            looked,
            acted,
            built_at,
            whole_around,
            declaring,
            owed_kinds,
            owed,
            replayed,
            lambdas,
            begun,
            subjects,
            statics_at_value,
            results,
            // Taken back first, above.
            captures: _,
            entries_stood,
        } = mark;
        self.entries_stood.truncate(entries_stood);
        self.statics_at_value.truncate(statics_at_value);
        self.events.truncate(events);
        luminus_structures::Part::back(&mut self.walk, walk);
        luminus_structures::Part::back(&mut self.faults, faults);
        self.fronts = fronts;
        self.brackets = brackets;
        self.definition = definition;
        self.branch_fields = branch_fields;
        self.held = held;
        self.new_values = new_values;
        self.sequences_holding = sequences_holding;
        self.undecided = undecided;
        self.leans.truncate(leans);
        self.looked.truncate(looked);
        self.acted = acted;
        self.built_at = built_at;
        self.whole_around = whole_around;
        self.declaring = declaring;
        self.owed_kinds.truncate(owed_kinds);
        self.owed.truncate(owed);
        luminus_structures::Part::back(&mut self.replayed, replayed);
        self.lambdas.truncate(lambdas);
        for (number, result) in results {
            if let Some(open) = self.lambdas.get_mut(number as usize) {
                open.result = result;
            }
        }
        self.begun = begun;
        self.subjects = subjects;
    }
}

/// What the count keeps: what it logged and kept since a mark stays
/// where kept, and goes where taken back. Whether a bracket closed on
/// another check is not taken back. O(1) to mark beside the depth of
/// the walk; O(what was logged and kept since) to take back.
impl luminus_structures::Part for CountKept {
    type Mark = CountKeptMark;

    fn mark(&mut self) -> CountKeptMark {
        CountKeptMark {
            log: self.mark_log(),
            memos: self.memos.mark(),
            leans_at: self.leans_at.len(),
        }
    }

    fn keep(&mut self, mark: CountKeptMark) {
        self.memos.keep(mark.memos);
    }

    fn back(&mut self, mark: CountKeptMark) {
        let CountKeptMark {
            log,
            memos,
            leans_at,
        } = mark;
        self.back_log(log);
        self.memos.back(memos);
        self.leans_at.truncate(leans_at);
    }
}
