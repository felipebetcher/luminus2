//! The events the walk writes (`CountKept`): the positions it enters and
//! leaves, the subjects it asks and takes, the parts it stands for, the
//! functions, branches and statements it begins and ends, the calls that
//! are no term and the reasons for an action, each logged where the walk
//! stands (`position.rs`).
//!
//! Time: O(1) for each event logged; a subject taken costs the subjects
//! asked after it and still open. Space: one event for each part written
//! in a counted position.

use super::*;

impl CountKept {
    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub(crate) fn lean(&mut self, leaned: Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`): the end of the
    /// block judges each (`Check::block_ends`).
    pub fn take_leans(&mut self) -> Vec<(Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Runs `log` with the count standing at `place`, as where a part
    /// taken earlier stood. O(1) beside `log`.
    pub fn logged_at<T>(&mut self, place: Spot, log: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, position::CountPlace(place), log)
    }

    /// Whether the walk stands inside the record of a statement that
    /// declares types, which are not whole until it ends. O(1).
    pub fn declares(&mut self, declaring: bool) {
        self.declaring = declaring;
    }

    /// A sequence that holds what may not end begins or ends. O(1).
    pub fn sequence_holds(&mut self, begins: bool) {
        match begins {
            true => self.sequences_holding += 1,
            false => self.sequences_holding -= 1,
        }
    }

    /// A term written back is read, or its reading ended: nothing in it
    /// is counted. O(1).
    pub fn reading_back(&mut self, begins: bool) {
        self.walk.positions_mut().reading_back(begins);
    }

    /// The copies the replays of the block demanded since they were last
    /// taken, each with the member whose body demanded it and the place
    /// of its call. O(1).
    pub fn take_demanded(&mut self) -> Vec<crate::replay::compiled::Demanded> {
        self.replayed.take_demanded()
    }

    /// The parts begun in the statement in work are forgotten, as a
    /// statement starts. O(the parts).
    pub fn forget_begun(&mut self) {
        self.begun.clear();
    }

    /// Says that a bracket closed on this check that opened on another,
    /// or a statement was started inside a bracket: it ends no statement
    /// and is admitted nowhere. O(1).
    pub fn mark_replaced(&mut self) {
        self.replaced = true;
    }

    /// The value of a definition at the top level begins: where a
    /// function may have keys. What it answers is given back to
    /// `definition_value_ends`. O(1).
    pub fn definition_value_begins(&mut self) -> Option<(usize, u32)> {
        let depth = self.walk.positions().depth();
        self.definition.replace(depth)
    }

    /// The value of a definition at the top level ended. O(1).
    pub fn definition_value_ends(&mut self, around: Option<(usize, u32)>) {
        self.definition = around;
    }

    /// Enters the value of a definition at the top level whose type is
    /// found from it, `type_`, an unknown until the value is walked, none
    /// for a function written with its signature: the checker computes
    /// it where its type is `free`
    /// (`Computes::WhereFree`). The rule that takes the value says it is
    /// that (`SubjectKind::Computed`), which the replay reads; the walk
    /// stands in it meanwhile. Whether something was counted, for
    /// `found_definition_ends`. O(1).
    pub fn found_definition_begins(&mut self, type_: Option<crate::value::Value>) -> bool {
        let counted = self.walk.positions().counted();
        if counted {
            self.walk
                .positions_mut()
                .enter(crate::here::Standing::Constant {
                    computes: crate::log::Computes::WhereFree,
                    type_,
                });
        }
        counted
    }

    /// The walk of the value `found_definition_begins` entered ended.
    pub fn found_definition_ends(&mut self, counted: bool) {
        if counted {
            self.walk.positions_mut().leave_counted();
        }
    }

    /// A statement in front of the statement that began at `depth`
    /// begins, where nothing is erased: its events stand there
    /// (`InFront`). O(1).
    pub fn front_begins(&mut self, depth: StatementDepth) -> Option<u32> {
        let began = depth.0;
        // A statement where something is counted takes in front of it
        // only what was walked where something is: the term of one
        // written from where nothing is would run, and its events would
        // stand nowhere.
        if began.is_some() && !self.walk.positions().counted() {
            self.front_out_of_place = true;
        }
        began
            .filter(|_| self.walk.positions().counted())
            .map(|began| {
                self.push(crate::log::Event::Front { began });
                let front = self.events.len() as u32 - 1;
                self.fronts.push(InFront {
                    began,
                    front,
                    beginning: depth.3,
                    at_front: (self.new_values, self.undecided.len() as u32),
                });
                front
            })
    }

    /// The statement in front ended. O(1).
    pub fn front_ends(&mut self) {
        self.push(crate::log::Event::EndFront);
        self.fronts.pop();
    }

    /// A member written inside the member in work begins, `whole` saying
    /// whether the part around was given whole. O(1).
    pub fn member_inside_begins(&mut self, member: luminus_terms::Member, whole: bool) {
        self.whole_around.push(whole);
        self.log(crate::log::Event::Member(member));
    }

    /// The member written inside ended: the part around is as whole as
    /// it was. O(1).
    pub fn member_inside_ends(&mut self) {
        self.log(crate::log::Event::EndMember);
        if self.whole_around.pop() == Some(true) {
            self.built_at = Some(self.events.len());
        }
    }

    /// A slot of the log for what may not end where a part is taken,
    /// said once a walk taken up later gives the part; none where the
    /// walk stands erased. O(1).
    pub fn holding_slot(&mut self) -> Option<u32> {
        self.walk.positions().counted().then(|| {
            self.push(crate::log::Event::Holding);
            self.events.len() as u32 - 1
        })
    }

    /// Says what a slot of the log for what may not end holds: nothing,
    /// where it holds nothing yet, or what may not end at `place`. O(1).
    pub fn fill_holding_slot(&mut self, slot: u32, place: Option<Spot>) {
        if let Some(event) = self.events.get_mut(slot as usize) {
            match place {
                None => {
                    if matches!(event, crate::log::Event::Holding) {
                        *event = crate::log::Event::HoldsNothing;
                    }
                }
                Some(place) => *event = crate::log::Event::MayNotEnd { place },
            }
        }
    }

    /// Keeps what the body of a function ran (`memos.rs`).
    pub fn keep_ran(&mut self, function: luminus_terms::Term, ran: crate::action::Ran) {
        self.memos.keep_ran(function, ran);
    }

    /// Says that the type of its function calls through a binder.
    pub fn call_through(&mut self, local: crate::value::Local) {
        self.memos.call_through(local);
    }

    /// Notes that a statement reserved in front was leaned on. O(1).
    pub fn leans_on(&mut self, leaned: Leaned) {
        self.leans.push(leaned);
    }
}

impl CountKept {
    /// Where the count stands, for a part walked later: its record is
    /// opened here where it is not erased. O(1).
    pub fn count_stood(&mut self) -> CountStood {
        self.lambda_waited();
        let splice = (self.walk.positions().counted()).then(|| {
            let record = self.new_record(true);
            (self.place(record, false), record)
        });
        CountStood {
            splice,
            walk: self.walk.stood(),
        }
    }

    /// A lambda begins where the walk stands, inside the innermost one
    /// open: `locals` is where the locals made stand, so that one made
    /// before is one it captures. A lambda that stands in a type is in
    /// that type position whole, so it captures nothing
    /// (`language/syntax.md`, What no lambda captures). O(1).
    pub(crate) fn lambda_begins(
        &mut self,
        locals: crate::value::LocalsMade,
        kind: Kinded<Unknown>,
    ) {
        let types = self.walk.positions().lambda_opens();
        let open = self.innermost_lambda().map_or(0, |lambda| lambda.open) + 1;
        let around = self.walk.enter_lambda(self.lambdas.len() as u32);
        self.lambdas.push(Lambda {
            locals,
            kind,
            result: None,
            types,
            around,
            open,
            waited: false,
        });
    }

    /// The innermost lambda open ends: the one around it is innermost
    /// again, and so is the type position it opened in. O(1).
    pub(crate) fn lambda_ends(&mut self) {
        if let Some(lambda) = self.innermost_lambda() {
            self.walk.leave_lambda(lambda.around);
            self.walk.positions_mut().lambda_ends(lambda.types);
        }
    }

    /// Notes that a walk taken up later stands in the innermost lambda
    /// open, if one is (`WalkLeft`). An attempt given up leaves the note
    /// on a lambda begun before it, which then keeps a type from no
    /// walk: a memo it costs, never an answer. O(1).
    fn lambda_waited(&mut self) {
        if let Some(lambda) = self
            .walk
            .lambda()
            .and_then(|number| self.lambdas.get_mut(number as usize))
        {
            lambda.waited = true;
        }
    }

    /// Where the count stands, for a reading that is taken back: as
    /// `count_stood`, with no record opened, since nothing it logs is
    /// kept but what it captures (`captures_kept`). O(1).
    fn count_standing(&self) -> CountStood {
        CountStood {
            splice: None,
            walk: self.walk.stood(),
        }
    }

    /// An entry made where the walk stands: where a mention of a local
    /// here may be a capture (`may_capture_here`), where the count stands
    /// is kept, and its solution is read there once it is given
    /// (`entry_stood`). O(1).
    pub fn entry_made_here(&mut self, unknown: Unknown) {
        if self.may_capture_here() {
            self.lambda_waited();
            let stood = self.count_standing();
            self.entries_stood.push((unknown, stood));
        }
    }

    /// Keeps the captures a reading taken back noted where the count
    /// stood at `stood`, as captures of the lambda open there: a mention
    /// in a lambda the reading wrote is the solution's, and so a capture
    /// of the lambda the solution stands in, of a local made before that
    /// lambda began. Each is of the scope given, under its refinement, so
    /// it holds only what was made before the reading: the local, its
    /// path, where it stood, and that lambda's kind and result. O(the
    /// captures).
    pub fn captures_kept(
        &mut self,
        captures: Vec<Capture>,
        stood: &CountStood,
        (environment, refinement): (crate::value::Environment, Option<crate::value::Refinement>),
    ) {
        let Some(lambda) = stood
            .walk
            .lambda()
            .and_then(|number| self.lambdas.get(number as usize))
            .copied()
        else {
            return;
        };
        for capture in captures {
            if capture.local.made_since(lambda.locals) {
                continue;
            }
            self.captures.push(Capture {
                environment,
                refinement,
                kind: lambda.kind,
                result: lambda.result,
                ..capture
            });
        }
    }

    /// What stands raised where a part walked now stands in the order the
    /// statements are placed, for a part walked later (`RaisedStood`).
    /// Calls not bound stand in the order they were raised, and each
    /// statement written in front leaves out what its statement in work
    /// raised before it began, which is placed after it. O(f log f in the
    /// statements in front in work f, and the members not decided yet the
    /// calls lean on).
    #[must_use]
    pub fn raised_stood(&self) -> RaisedStood {
        let new_values = self.new_values
            - placed_after(
                self.fronts
                    .iter()
                    .map(|front| (front.beginning.0, front.at_front.0)),
                self.new_values,
            )
            .map(|(from, to)| to - from)
            .sum::<u32>();
        let length = self.undecided.len() as u32;
        let mut undecided = Vec::with_capacity(self.undecided.len());
        let mut kept = 0;
        for (from, to) in placed_after(
            self.fronts
                .iter()
                .map(|front| (front.beginning.1, front.at_front.1)),
            length,
        ) {
            undecided.extend_from_slice(&self.undecided[kept as usize..from as usize]);
            kept = to;
        }
        undecided.extend_from_slice(&self.undecided[kept as usize..]);
        RaisedStood {
            new_values,
            undecided,
        }
    }

    /// Stands the count where a part walked later stood, the events of
    /// its walk written into its record, with what its statement had
    /// raised there. O(the members not decided yet each leans on).
    pub fn count_resumes(&mut self, stood: &CountStood, raised: &RaisedStood) -> CountResumed {
        let count = self;
        let around = RaisedStood {
            new_values: std::mem::replace(&mut count.new_values, raised.new_values),
            undecided: std::mem::replace(&mut count.undecided, raised.undecided.clone()),
        };
        let resumed = CountResumed {
            walk: count.walk.resume(&stood.walk),
            splice: stood.splice,
            around,
        };
        if let Some((_, record)) = stood.splice {
            count.writing.push(record);
        }
        resumed
    }

    /// Where the driver last said what it walks stands (`at`), or where
    /// the walk taken up stood: none, zero, where it said nothing yet.
    #[must_use]
    pub fn standing_spot(&self) -> Spot {
        self.walk.place()
    }

    /// Says that the calls typed since a mark are bound: a statement in
    /// front of the one in work names what they give, or a function
    /// holds them in its body. O(1).
    pub fn bound_since(&mut self, mark: Raised) {
        self.new_values = mark.new;
        self.undecided.truncate(mark.undecided as usize);
    }

    /// Whether the part walked since it `began` needs a statement in
    /// front of the statement in work to name what it gives: `Term`
    /// where it stands where it is, since it holds no call that is no
    /// term or none may stand here, where the rules refuse it in place
    /// (rule 6 of `language/theory.md`, Rules); `NoTerm` where it gives a
    /// new value; `Undecided` where it does where a member not decided
    /// yet is an action. Read from the mark the `Began` holds, so the
    /// answer is of the part and of nothing typed before it. O(1).
    #[must_use]
    pub fn front_needed(&self, began: &Began) -> Verdict {
        if !self.position_here().new_value_stands() {
            return Verdict::Term;
        }
        self.verdict_since(began.raised())
    }

    pub(crate) fn log(&mut self, event: Event) {
        if self.walk.positions().counted() {
            self.push(event);
        }
    }

    pub fn fault(&mut self, kind: FaultKind, local: Option<Local>, other: Option<Spot>) {
        self.faults.fault_at(self.walk.place(), kind, local, other);
    }

    /// What the subject was, said by the rule that was given it. Its
    /// position holds what its record logged since it was asked, so it is
    /// taken only while it is the innermost subject open in its record:
    /// those asked after it there and not taken are nothing from here on,
    /// and one taken out of its turn, after a subject asked before it in
    /// its record, is refused at the replay in every build (`misplaced`).
    /// A walk taken up later goes on in the record it stood in, so its
    /// subjects keep their turn there. O(the subjects asked after it).
    pub fn take_subject(&mut self, subject: &Subject, kind: SubjectKind) -> Option<u32> {
        let event = subject.0?;
        let Some(at) = self.subjects.iter().rposition(|&open| open == event) else {
            self.misplaced = true;
            return None;
        };
        let record = self.owner[event as usize];
        let after = self.subjects.split_off(at);
        let owner = &self.owner;
        self.subjects.extend(
            after
                .into_iter()
                .skip(1)
                .filter(|&open| owner[open as usize] != record),
        );
        if !self.walk.positions().counted() {
            return None;
        }
        // A statement in front stands where its statement began, so a
        // position entered after that and before it is set aside while it
        // is written (`Event::Front`): one taken inside it would leave the
        // rest of the statement in a position it does not stand in.
        assert!(
            self.fronts
                .last()
                .is_none_or(|front| event < front.began || event > front.front),
            "a subject entered before a statement in front is taken inside it"
        );
        self.events[event as usize] = Event::EnterSubject {
            kind,
            place: self.walk.place(),
        };
        self.push(Event::Leave);
        Some(event)
    }

    /// Says that the position entered since `mark`, the result of the
    /// function that is the value of the definition, holds what is
    /// written in it; nothing where none was entered, as for an erased
    /// one. O(1).
    pub fn hold_here(&mut self, mark: u32) {
        let serial = self.walk.positions().serial();
        if self.walk.positions().counted()
            && self.walk.positions().innermost().is_some()
            && serial > mark
        {
            self.held.insert(serial);
        }
    }

    pub fn enter_erased(&mut self) {
        self.walk.positions_mut().enter_erased();
    }

    /// Enters an erased position that is a type: the type of a binder, a
    /// result, a motive, a hypothesis, what a statement or a `cast`
    /// states. A mention there is no capture (`language/syntax.md`, What
    /// no lambda captures).
    pub fn enter_type(&mut self) {
        self.walk.positions_mut().enter_type();
    }

    /// A field read of a path walked since `since`: the captures its
    /// walk noted, which are of the local the path starts at, are of that
    /// field alone, since a capture is a path. Whoever asks knows the
    /// part walked is a path by its term. O(the captures noted since).
    pub fn capture_narrowed(&mut self, since: Raised, field: u32) {
        for capture in self.captures.iter_mut().skip(since.captures as usize) {
            capture.path.push(field);
        }
    }

    /// Whether a mention of `local` where the walk stands would capture
    /// it: a lambda is open around the walk and the local was made before
    /// it began. The rule of a variable notes such a mention
    /// (`captured`), and the search for tokens asks it of each token in
    /// scope, since a lambda uses no token of the scope around it
    /// (`language/syntax.md`, Lambdas). O(1).
    pub fn made_outside_lambda(&self, local: Local) -> bool {
        self.innermost_lambda()
            .is_some_and(|lambda| !local.made_since(lambda.locals))
    }

    /// How many lambdas are open around the walk: a lambda's own body is
    /// where as many are open as where it began, and one more.
    pub fn lambdas_open(&self) -> usize {
        self.innermost_lambda()
            .map_or(0, |lambda| lambda.open as usize)
    }

    /// The position of the body of a function of result `type_`, in the
    /// body of a tracked function or not: its result is held as the
    /// field of a value held `tracked` there.
    pub(crate) fn result_standing(in_tracked: bool, type_: Value) -> Standing {
        let inside = if in_tracked {
            Held::Tracked
        } else {
            Held::Linear
        };
        Standing::Result { type_, inside }
    }

    /// What the position the walk stands at is (`here.rs`): the one
    /// answer every reader asks. O(the positions entered since the
    /// function around).
    #[must_use]
    // tidy(decides positions_here): the one answer to what the position the walk stands at is
    pub fn position_here(&self) -> Here {
        self.walk.positions().here()
    }

    /// Enters a position that is not known to be erased.
    pub(super) fn flow(&mut self, standing: Standing) {
        self.walk.positions_mut().enter(standing);
    }

    /// Enters the value of a name whose type is found from the value,
    /// and leaves it: the answer of the first is given to the second.
    pub fn enter_untyped(&mut self) -> bool {
        let counted = self.walk.positions().counted();
        if counted {
            self.flow(Standing::Untyped);
        }
        counted
    }

    pub fn leave_untyped(&mut self, counted: bool) {
        if counted {
            self.walk.positions_mut().leave_counted();
        }
    }

    /// Says that a part walked stands here: its record is read here, for
    /// what it owes alone where nothing is counted (`Event::Part`). A
    /// record is placed once: a part a rule takes twice, as a subject and
    /// as a value, stands where it was first taken. O(1).
    pub fn stands(&mut self, logged: Logged) {
        if self.records[logged.record as usize].early {
            self.taken_where_placed_early(logged.record);
            return;
        }
        if logged.is_empty() || self.said(logged.record) {
            return;
        }
        let erased = !self.walk.positions().counted();
        self.place(logged.record, erased);
    }

    /// Says that the events of a part walked stand nowhere: the uses it
    /// logged are none on any path. O(1).
    pub fn placed_nowhere(&mut self, logged: Logged) {
        if self.records[logged.record as usize].early {
            // The engine read it where it was walked.
            self.misplaced = true;
            return;
        }
        if logged.is_empty() || self.said(logged.record) {
            return;
        }
        self.records[logged.record as usize].stands = Stands::Nowhere;
        self.nowhere.push(logged.record);
    }

    /// The first take of a part the engine placed early: it stands there
    /// where its `Part` is the last event of the record it was opened
    /// inside, in a position as erased as where it opened. O(1).
    fn taken_where_placed_early(&mut self, record: u32) {
        let placed = self.records[record as usize];
        let Stands::At(part) = placed.stands else {
            return;
        };
        let here = self.records[placed.within as usize].last == part
            && placed.erased == (!self.walk.positions().counted());
        if !here {
            self.misplaced = true;
        }
        self.records[record as usize].early = false;
        self.taken_early.push(record);
    }

    /// Says that a rule was told what a walk taken up gave (`walk_gave`).
    /// O(1).
    pub fn walk_spent(&mut self) {
        self.walks_unsaid = self.walks_unsaid.saturating_sub(1);
    }

    /// Says that what was just written holds what a sequence holds: a
    /// part bound in front of a statement of it was counted as bound
    /// there, and the sequence, as a part of what holds it, gives a new
    /// value, or one where a member not decided yet is an action.
    pub fn gives(&mut self, holds: &Holds) {
        match holds.verdict {
            Verdict::NoTerm => self.new_values += 1,
            Verdict::Undecided => self.undecided.extend_from_slice(&holds.members),
            Verdict::Term => {}
        }
    }

    /// Leaves the position entered last.
    pub fn leave(&mut self) {
        if self.walk.positions_mut().leave() {
            self.push(Event::Leave);
        }
    }

    /// The value of a definition that is a cell of static memory: what
    /// the checker computes is the content it starts with, of the type it
    /// holds, judged by its form alone (`Computes::Content`). O(1).
    pub fn content_ends(&mut self, entry: Entry, content: Value, held: Value) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                value,
                type_,
                computes,
                ..
            }) = self.events.get_mut(event as usize)
        {
            *value = Some(content);
            *type_ = held;
            *computes = Computes::Content;
        }
    }

    /// What the part of a constant standing computes to, and its type
    /// where it was found from the value.
    pub fn constant_ends(&mut self, entry: Entry, value: Value, type_: Value) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                value: given,
                type_: stated,
                ..
            }) = self.events.get_mut(event as usize)
        {
            *given = Some(value);
            *stated = type_;
        }
    }

    /// The constant standing entered at `entry` is the value of the call
    /// at `place`, entered once its arguments are walked: it stands at
    /// the call, and reads the parts walked from `since` on, so a part
    /// among them that met a fault is one its value rests on
    /// (`replay/closed.rs`, `Start`).
    pub fn constant_of_call(&mut self, entry: Entry, since: Entry, place: Spot) {
        if let Some(event) = entry.0
            && let Some(Event::EnterConstant {
                since: reads,
                place: stands,
                ..
            }) = self.events.get_mut(event as usize)
        {
            *reads = since.0;
            *stands = place;
        }
    }

    /// A field a `match` or a statement bound out of a value, with the
    /// mark of its binder; `inside` is the subject it is a field of and
    /// the number of the field.
    /// Marks the fields of the branch entered now, which the next
    /// `count` binds logs: its driver then says where each stands.
    pub fn branch_fields_begin(&mut self, count: usize) {
        self.branch_fields = (self.events.len() as u32, count as u32);
    }

    /// What may not end stands here: refused where nothing runs, or in a
    /// tracked function, which the replay says where it is not known
    /// now.
    pub fn may_not_end_here(&mut self) {
        let place = self.walk.place();
        if !self.walk.positions().counted() || self.walk.positions().in_tracked() {
            self.fault(FaultKind::MayNotEndErased, None, None);
        } else {
            self.log(Event::MayNotEnd { place });
        }
    }

    /// The static cell mentioned here, refused but as the whole value of
    /// a definition at the top level, whatever computes it. This is the
    /// one place it is refused: a value the checker computes that is
    /// stuck at a call of the cell rests on the mention refused here, and
    /// is not said again (`replay/closed.rs`). At the value of a
    /// definition, where it stood is kept, so that the value of that
    /// definition alone is read for the cell (`definition_computed`).
    /// O(1).
    pub fn static_mentioned(&mut self) {
        if self.at_value_of_definition() {
            let at = self.events.len() as u32;
            self.statics_at_value.push(at);
        } else {
            self.fault(FaultKind::StaticElsewhere, None, None);
        }
    }

    /// An `unbounded` loop whose function carries no `Obligations` of its
    /// thread with nothing owed, where code runs: one where nothing runs,
    /// or in a tracked function, is refused as what may not end.
    pub fn unbounded_owes(&mut self) {
        if self.walk.positions().counted() && !self.walk.positions().in_tracked() {
            self.fault(FaultKind::UnboundedOwes, None, None);
        }
    }

    /// Whether a part walked now, where nothing runs, may be bound in
    /// front of the statement that began at `depth`: that statement is
    /// one where nothing runs, and the part stands in no type it opened
    /// since. A part in a type, or in an erased argument of a statement
    /// that runs, has no statement there. O(1).
    #[must_use]
    pub fn erased_in_front_of(&self, depth: &StatementDepth) -> bool {
        self.walk.positions().in_no_type_since(depth.1)
    }

    /// Whether a part walked now, where nothing is counted, stands in
    /// the statement that began at `depth`, one where something is: a
    /// statement bound in front of it from here would run, and its events
    /// stand nowhere (`front_begins`). O(1).
    #[must_use]
    pub fn erased_in_counted(&self, depth: &StatementDepth) -> bool {
        depth.0.is_some() && !self.walk.positions().counted()
    }

    /// A call compiled here, of a function with instance binders, in the
    /// body of `member`: the replay asks whether it demands a copy
    /// (`statements/copies.rs`).
    pub fn copy_called(
        &mut self,
        function: Value,
        arguments: crate::value::Arguments,
        member: Option<luminus_terms::Member>,
    ) {
        let place = self.walk.place();
        self.log(Event::Copy {
            function,
            arguments,
            member,
            place,
        });
    }

    pub fn erased_mention(&mut self) {
        let place = self.walk.place();
        self.log(Event::ErasedMention { place });
    }

    /// A call of a function, erased or not, with the verdict of the
    /// rule: a call that is no term gives a new value, and stands only
    /// where code runs. `members` are those not decided yet that the
    /// verdict leans on; `runs_action` says the callee is an action that
    /// runs, and `runs` that it is a function that runs and no label it
    /// jumps to. `place` is where the rule began: its parts, walked since,
    /// moved the place in force to the last of them.
    /// Logs a look at these tokens (`looks.rs`), wherever it stands:
    /// one where nothing runs is logged too, since the count asks where
    /// its tokens were. `runs` says the look is the load of a tag where
    /// code runs.
    pub fn look(&mut self, tokens: Vec<Value>, runs: bool) {
        let place = self.walk.place();
        let start = self.looked.len() as u32;
        self.looked.extend(tokens);
        let end = self.looked.len() as u32;
        self.push(Event::Look {
            start,
            end,
            runs,
            place,
        });
    }

    /// A reason the member in work is an action, where what is typed now
    /// runs: the replay says whether it does.
    pub fn reason(&mut self, reason: Reason, decided: Option<bool>) {
        if !self.walk.positions().counted() || self.walk.positions().in_tracked() {
            return;
        }
        match (reason, decided) {
            (_, Some(false)) => {}
            (_, Some(true)) => self.acted += 1,
            (Reason::Member(member), None) => self.leans.push(Leaned::Member(member)),
            (Reason::Own, None) => self.acted += 1,
        }
        self.push(Event::Reason(reason));
    }

    /// Says that the part walked next is given whole to a binder of a
    /// constructor, of a former or of a tuple, or that no such part
    /// starts here.
    pub fn given_starts(&mut self, built: bool) {
        self.built_at = (built && self.walk.positions().counted()).then_some(self.events.len());
    }

    /// Whether what is typed now is the whole of a part given to a
    /// constructor or to a tuple: the name of a definition there is held,
    /// and runs nothing. It is, where nothing was logged since the part
    /// started.
    #[must_use]
    pub fn given_whole(&self) -> bool {
        self.built_at == Some(self.events.len())
    }

    /// Whether the walk of the statement in work logged an error where it
    /// stood (`Faults`): what the stages then fail to fill may rest
    /// on it. A read that makes nothing. O(the faults it logged).
    #[must_use]
    pub fn logged_an_error(&self) -> bool {
        self.faults.logged_an_error()
    }

    /// Takes the faults the walk of the statement in work logged
    /// (`Faults`), for a statement that fails to say.
    pub fn take_logged(&mut self) -> Vec<Fault> {
        self.faults.take_logged()
    }

    pub fn called_through_not_known(&mut self) {
        self.fault(FaultKind::CalledThroughNotKnown, None, None);
    }

    pub fn called_through_may_not_end(&mut self) {
        self.fault(FaultKind::CalledThroughMayNotEnd, None, None);
    }

    /// The end of a function: what its body ran, for a call through it.
    /// The calls of its body are those of the function, not of what
    /// holds it.
    pub fn function_ends(&mut self, begun: FunctionMark) -> Ran {
        let place = self.walk.place();
        self.log(Event::EndFunction { place });
        self.walk.leave_main(begun.around_main);
        if begun.lambda {
            self.lambda_ends();
        }
        self.walk.positions_mut().function_ends();
        self.bound_since(begun.raised);
        if self.acted > begun.surely {
            Ran::Action
        } else if self.leans.len() as u32 > begun.leans {
            Ran::Leans {
                start: begun.leans,
                end: self.leans.len() as u32,
            }
        } else {
            Ran::Nothing
        }
    }

    /// The end of the rest of a sequence a label made its body: what it
    /// runs is what the sequence runs, so its calls stay those of the
    /// sequence.
    pub fn rest_ends(&mut self) {
        let place = self.walk.place();
        self.log(Event::EndFunction { place });
        self.walk.positions_mut().function_ends();
    }

    /// The members not decided yet of a range of those leaned on.
    pub(crate) fn leaned(&self, start: u32, end: u32) -> &[Leaned] {
        &self.leans[start as usize..end as usize]
    }

    /// The branches of a `match` begin.
    pub fn branches_begin(&mut self) {
        self.log(Event::Branches);
    }

    pub fn branch_begins(&mut self) {
        self.log(Event::Branch);
    }

    /// The function of the join point `local` ended.
    pub fn join_function_ends(&mut self, local: Local) {
        self.log(Event::JoinEnds { local });
    }

    /// A call of the join point `local`.
    pub fn join_point_called(&mut self, local: Local) {
        self.log(Event::JoinCalled { local });
    }

    /// A branch no value reaches: of a constructor that does not fit or
    /// is never built, or a default that stands for none.
    pub fn unreached_branch_begins(&mut self) {
        self.log(Event::Branch);
        self.log(Event::Unreached);
    }

    /// A variable the branch in work learns the value of, which the
    /// rule has defined: the replay defines it again where the branch
    /// stands, since a class may be asked there.
    pub fn refined(&mut self, local: Local, value: Value) {
        self.log(Event::Refine { local, value });
    }

    /// How many constructors fit the type of a subject taken apart, once
    /// its rule knows.
    pub fn subject_fits(&mut self, subject: Option<u32>, fitting: u32) {
        if let Some(event) = subject
            && let Some(Event::EnterSubject {
                kind: SubjectKind::Taken { constructors, .. },
                ..
            }) = self.events.get_mut(event as usize)
        {
            *constructors = fitting;
        }
    }

    /// Says that the branch in work is the default branch of the
    /// subject taken apart.
    pub fn default_begins(&mut self, subject: Option<u32>) {
        let Some(event) = subject else {
            return;
        };
        self.log(Event::GivenBack { subject: event });
    }

    pub fn branch_ends(&mut self) {
        let place = self.walk.place();
        self.log(Event::EndBranch { place });
    }

    pub fn branches_end(&mut self) {
        self.log(Event::EndBranches);
    }

    /// Forgets the log of a member that is given up.
    pub fn discard_count(&mut self) {
        self.declaring = false;
        self.clear_log();
        self.faults.clear();
        self.walk.positions_mut().restart();
        self.held.clear();
        self.whole_around.clear();
        self.new_values = 0;
        self.sequences_holding = 0;
        self.undecided.clear();
    }

    /// The reasons the replays since the last call found for a member to
    /// be an action, in the order of the log: for the member in work, or
    /// for the member named, whose function stood around the reason
    /// (`member_inside`).
    pub fn take_reasons(&mut self) -> Vec<(Option<Member>, Reason)> {
        self.replayed.take_reasons()
    }
}

impl CountKept {
    /// The calls typed in a statement that ends and bound nowhere that
    /// lean on members not decided yet stand where the statement does:
    /// each member is leaned on at `spot`, refused where the end of the
    /// block finds it an action, as a call that is no term is refused
    /// where the statement ends. O(those members).
    pub fn statement_leans(&mut self, spot: Spot) {
        for leaned in std::mem::take(&mut self.undecided) {
            self.lean(leaned, spot);
        }
    }

    /// Nothing runs at the top level (`language/syntax.md`, Definitions):
    /// a call that is no term in the value of a definition is refused by
    /// the replay where it stands, as anywhere no such call may stand
    /// (`replay/runs.rs`), and one that leans on members not decided yet
    /// leans on them here.
    pub fn nothing_runs_since(&mut self, mark: Raised) {
        match self.verdict_since(mark) {
            Verdict::NoTerm => {}
            Verdict::Undecided => {
                let place = self.walk.place();
                for member in self.undecided_since(mark).to_vec() {
                    self.lean(member, place);
                }
            }
            Verdict::Term => {}
        }
        self.bound_since(mark);
    }

    /// Enters the position of the body of a function.
    pub fn enter_result(&mut self, type_: Value) {
        if self.walk.positions().counted() {
            let place = self.walk.place();
            self.push(Event::EnterResult { type_, place });
            let in_tracked = self.walk.positions().in_tracked();
            self.flow(CountKept::result_standing(in_tracked, type_));
        } else {
            self.walk.positions_mut().enter_erased();
        }
    }

    pub fn called(
        &mut self,
        place: Spot,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned],
        (runs_action, runs): (bool, bool),
        instruction: Option<Instructed>,
    ) {
        match verdict {
            Verdict::NoTerm if !self.walk.positions().counted() => {
                self.fault(FaultKind::NoTermWhereNothingRuns, None, None);
                self.faults.logged_last();
            }
            Verdict::NoTerm => self.new_values += 1,
            Verdict::Undecided if !self.walk.positions().counted() => {
                if !self.position_here().read_back() {
                    for &member in members {
                        self.lean(member, place);
                    }
                }
            }
            Verdict::Undecided => {
                self.undecided.extend_from_slice(members);
                let start = self.leans.len() as u32;
                self.leans.extend_from_slice(members);
                let end = self.leans.len() as u32;
                self.log(Event::Leans { start, end, place });
            }
            Verdict::Term => {}
        }
        let no_term = verdict == Verdict::NoTerm;
        let erased = kind == Kind::Erased;
        let checked = kind == Kind::Checked;
        // An observation runs nothing, and the atomic region places it.
        let observes = matches!(
            instruction,
            Some(Instructed::Named(Instruction::Observation, _))
        );
        if erased || no_term || checked || runs || observes {
            self.log(Event::Call {
                erased,
                checked,
                no_term,
                runs_action,
                runs,
                instruction,
                place,
            });
        }
    }

    /// Tells whoever runs the rules that what stands here is refused
    /// where a member not decided yet is an action.
    pub fn lean_here(&mut self, leaned: Leaned) {
        let place = self.walk.place();
        self.lean(leaned, place);
    }
}

/// The ranges of what was raised that stand after where a part walked now
/// stands: for each statement in front in work, what its statement in
/// work raised between where it began and where the statement in front
/// began, `ranges`, cut at `length`, what stands raised now. They are
/// given in order and apart. O(r log r) in the ranges r.
fn placed_after(
    ranges: impl Iterator<Item = (u32, u32)>,
    length: u32,
) -> impl Iterator<Item = (u32, u32)> {
    let mut ranges: Vec<(u32, u32)> = ranges
        .map(|(from, to)| (from.min(length), to.min(length)))
        .filter(|(from, to)| from < to)
        .collect();
    ranges.sort_unstable();
    let mut joined: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
    for (from, to) in ranges {
        match joined.last_mut() {
            Some(last) if from <= last.1 => last.1 = last.1.max(to),
            _ => joined.push((from, to)),
        }
    }
    joined.into_iter()
}
