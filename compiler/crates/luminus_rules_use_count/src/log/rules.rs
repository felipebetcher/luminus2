//! What the layers of the rules above the count call of the log, and
//! whoever drives the rules cannot (`LogForRules` over `Counting`,
//! `LogReadsForRules` over `CountKept`): each method is written once, in
//! its `impl` here.
//!
//! Time: O(1) for each method but those that say their own. Space: none
//! beside the events they log.

use super::*;

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LogForRules<'s> {
    /// Closes the record of a walk taken up later and stands the count
    /// where it stood before. O(1) beside the parts it closes.
    fn count_resumed(&mut self, resumed: CountResumed);

    /// How many calls that are no term are typed and not bound: a mark
    /// for `verdict_since` and `bound_since`. O(1).
    #[must_use]
    fn raised(&self) -> Raised;

    /// What a walk taken up typed and did not bind, made in the attempt
    /// open now. O(1).
    fn walk_gave(
        &mut self,
        verdict: Verdict,
        members: Vec<Leaned>,
        new_value_stands: bool,
    ) -> WalkGave;

    /// Refuses a subject that gives a new value: a value a rule looks at
    /// has a name (`language/syntax.md`, Blocks).
    fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong>;

    /// The value of a definition begins: it stands in a position of its
    /// own, where a function may have keys, and nothing runs at the top
    /// level (`definition_ends`).
    fn definition_begins(&mut self, type_: Value) -> DefinitionBegun;

    /// Opens a bracket of a driver (`Driver`). O(1).
    fn bracket_opens(&mut self) -> Opened;

    /// Closes a bracket: whether it was open still, which it is unless an
    /// attempt given up inside it took back its opening. A bracket that
    /// closes on another check than it opened on, which its code put in
    /// the place of the one lent, closes nothing, and that check stands
    /// in a bracket from then on (`bracket_open`). O(1).
    fn bracket_closes(&mut self, opened: Opened) -> bool;

    /// A mention of a local, at the rule of a variable that stands in
    /// `environment`: where a lambda is open around it, the local was made
    /// before the innermost began, and it stands in no type position, it
    /// is a capture, erased or not, judged when the member is whole.
    fn captured(&mut self, local: Local, environment: crate::value::Environment);

    /// The type of the body of the lambda opened last, under its binders.
    fn lambda_result(&mut self, result: Value);

    /// Enters the position of a part given to a binder.
    fn enter_held(&mut self, type_: Value, mark: Option<Class>, to: Given) -> Result<(), Wrong>;

    /// A value the checker finds, an unknown of type `type_`, stands here
    /// for what the source wrote as `_` or left out: refused where the
    /// program asks a value here, at once where the class is known and
    /// at the replay where it waits (`Obligation::Found`).
    ///
    /// # Errors
    ///
    /// What reading the class of the type refuses.
    fn found_here(&mut self, unknown: Unknown, type_: Value, found: FoundFor) -> Result<(), Wrong>;

    /// Opens a record of its own for a part (`Check::part`), which is
    /// read only where `stands` places it, or where the engine places it
    /// early, for one walked where its rule asked it. O(1).
    fn apart_begins(&mut self, where_asked: bool) -> Apart;

    /// Closes the record `apart_begins` opened: the events written in
    /// it, none where an attempt given up took back its opening. O(1).
    fn apart_ends(&mut self, apart: Apart) -> Option<Logged>;

    /// A local a rule bound, with the mark of its binder; `inside` is the
    /// subject it is a field of, and `field` the number of the field.
    fn bound(&mut self, local: Local, mark: Option<Class>, inside: Option<u32>, field: u32);

    /// A name a sequence binds to a value, with the mark of its binder:
    /// `entered` is where the position of the value was entered, so that
    /// the name is closed where its value is.
    fn bound_to(&mut self, local: Local, mark: Option<Class>, entered: Entry);

    /// A local whose value the checker computes: a key, a binder whose
    /// type is a sort or a family of types of a function that runs, or a
    /// constant of a sequence (`language/values.md`, Constants and
    /// keys). It is closed, and has the class of its type, wherever it is
    /// bound: a key of a function that is erased is a key still, which a
    /// `type` that closes over it keeps (`language/compilation.md`,
    /// Layout).
    fn bound_constant(&mut self, local: Local);

    /// Enters the position of a part the checker computes, of a type.
    /// Where it stands where code runs, what it computes to is asked at
    /// the replay (`constant.rs`); `constant_ends` gives it.
    fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry;

    fn bound_out_of(
        &mut self,
        local: Local,
        mark: Option<Class>,
        at: (Option<u32>, u32),
        from: Value,
    );

    /// The value of a definition at the top level, where a mention of
    /// the static cell stood at it (`stood`): the static cell there is a
    /// cell only where it is called. Its name alone, `f = static;`, would
    /// make cells wherever `f` is called, where no mention of the cell is
    /// refused, and is refused here. The value is read for the call as it
    /// stands, never computed: a definition that mentions no static cell
    /// at its value is not read at all. O(1).
    fn definition_computed(&mut self, value: Value, stood: bool);

    fn mention_local(&mut self, local: Local) -> Value;

    /// `join` says the function is that of a join point: its body may
    /// read what is around it, but no value used once (`join.rs`).
    fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
        main: Option<Option<Global>>,
    ) -> FunctionMark;

    /// The end of a path whose value is of a type: where no constructor of
    /// it can be built, control never reaches it (rule 5 of Rules), and
    /// what the path leaves is excused.
    fn value_ends_path(&mut self, type_: Value);

    /// Asks what a rule owes of a class: now where the class is known, at
    /// the replay where it waits on an unknown, and when the block ends
    /// where it reads a `type` that lacks constructors.
    fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong>;

    /// Judges now what a term read aside owed of classes since `mark`,
    /// before the reading is taken back: the term is given to an open
    /// entry, so it stands in the block, and what its rules ask holds of
    /// it as the facts about levels it asked do (`give_checked`). A fault
    /// logged since refuses, and so does an obligation that judges one
    /// now, or that reads a `type` lacking constructors, since nothing
    /// keeps it past the reading. The answer is an unknown one of them
    /// waits on, where one does: whoever gave the term asks again once
    /// that is known. O(what was logged since).
    ///
    /// # Errors
    ///
    /// The fault, and `Given::Type` for an obligation not final.
    fn owed_since(&mut self, mark: Owing) -> Rule<Option<Unknown>>;

    /// The kind of a function type that states none, of these binders
    /// and this result (`class.rs`, `kind_found`), or the unknown that
    /// stands for it where it is not found yet.
    ///
    /// It is not found yet in two cases, and whoever runs the rules
    /// then makes an unknown for it (`Work::kind_unknown`); the term
    /// holds the unknown, so the kind has one place.
    ///
    /// - A class it reads waits on an unknown: the question is kept for
    ///   the driver (`take_kinds_waiting`), which asks it again when that
    ///   unknown is solved (`kind_asked`).
    ///   A rule that reads the kind meanwhile waits (`kind_read`), but
    ///   the rule of a function, which logs it for the replay.
    /// - It reads a `type` of the block that lacks constructors: the
    ///   class of such a type is the least its fields allow, and a
    ///   function type in a field may give the type its class and take
    ///   its kind from it. The kind stands at the least one until the
    ///   type has its last constructor, when all such kinds are found
    ///   together (`kinds_owed`), and is not final until then: a rule
    ///   that branches on it waits on its unknown, as on any (`kind_read`),
    ///   and finding it wakes the rule.
    fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>>;

    /// The kind a term holds, for a rule that branches on it.
    fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind>;

    /// The kind of a telescope as a term holds it: stated, or the
    /// unknown that stands for it.
    ///
    /// # Errors
    ///
    /// For a telescope of no function and no function type.
    fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong>;

    /// Finds, now that the `type` that lacked constructors has them all,
    /// the kinds that read it: all together, since one may read
    /// another, from the least each stood at and up until none rises,
    /// which is the least kinds that agree with the classes. Each is
    /// then final, which wakes what waited on it. O(the kinds squared)
    /// at worst, each a read of its binders.
    ///
    /// # Errors
    ///
    /// What `kind_found` refuses.
    fn kinds_owed(&mut self) -> Rule<()>;

    /// Takes a `Began` where a part is bound, or as unused: refused where
    /// it was made in an attempt given up, where one made after it is
    /// open still, or where the subject it was made of was taken. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where it is refused.
    fn began_taken(&mut self, began: &Began) -> Result<(), Wrong>;

    /// Asks, now that the block is whole, what the rules owed of a class
    /// that read a `type` that lacked constructors, and answers what is
    /// refused.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong>;
}

impl<'s> LogForRules<'s> for Counting<'_, 's> {
    fn count_resumed(&mut self, resumed: CountResumed) {
        if let Some((_, record)) = resumed.splice {
            self.count.writing.pop();
            self.parts_closed();
            self.count.close(record);
        }
        self.count.walk.resumed(resumed.walk);
        self.count.new_values = resumed.around.new_values;
        self.count.undecided = resumed.around.undecided;
    }

    fn raised(&self) -> Raised {
        Raised {
            new: self.count.new_values,
            undecided: self.count.undecided.len() as u32,
            attempt: self.work.attempt_now(),
            captures: self.count.captures.len() as u32,
        }
    }

    fn walk_gave(
        &mut self,
        verdict: Verdict,
        members: Vec<Leaned>,
        new_value_stands: bool,
    ) -> WalkGave {
        self.count.walks_unsaid += 1;
        WalkGave::new(verdict, members, self.work.attempt_now(), new_value_stands)
    }

    fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        self.work.alive(subject.2)?;
        match self.count.verdict_since(subject.1) {
            // Where no such call may stand it is refused as one where
            // nothing runs, and this rests on that.
            Verdict::NoTerm if !self.count.position_here().new_value_stands() => Ok(()),
            Verdict::NoTerm => Err(Wrong::NewValueInsideExpression),
            Verdict::Term | Verdict::Undecided => Ok(()),
        }
    }

    fn definition_begins(&mut self, type_: Value) -> DefinitionBegun {
        let entry = self.enter_constant(type_, Computes::WhereFree);
        let mark = self.raised();
        let around = self
            .count
            .definition
            .replace(self.count.walk.positions().depth());
        DefinitionBegun {
            entry,
            mark,
            around,
            type_,
        }
    }

    fn bracket_opens(&mut self) -> Opened {
        self.count.brackets += 1;
        Opened(self.count.brackets - 1, self.work.identity())
    }

    fn bracket_closes(&mut self, opened: Opened) -> bool {
        if opened.1 != self.work.identity() {
            self.count.replaced = true;
            return false;
        }
        let open = self.count.brackets == opened.0 + 1;
        if open {
            self.count.brackets -= 1;
        }
        open
    }

    fn captured(&mut self, local: Local, environment: crate::value::Environment) {
        let Some(lambda) = self.count.innermost_lambda() else {
            return;
        };
        if self.count.position_here().in_type() || local.made_since(lambda.locals) {
            return;
        }
        self.count.captures.push(Capture {
            local,
            path: Vec::new(),
            place: self.count.walk.place(),
            environment,
            refinement: self.machine.region().refined(),
            kind: lambda.kind,
            result: lambda.result,
        });
    }

    fn lambda_result(&mut self, result: Value) {
        if let Some(lambda) = self
            .count
            .walk
            .lambda()
            .and_then(|number| self.count.lambdas.get_mut(number as usize))
        {
            lambda.result = Some(result);
        }
    }

    fn enter_held(&mut self, type_: Value, mark: Option<Class>, to: Given) -> Result<(), Wrong> {
        if self.count.walk.positions().counted() {
            let in_tracked = self.count.walk.positions().in_tracked();
            // Where the class of the value around waits, it is held alone
            // here; the replay asks again once it is known.
            let enclosing = match self.enclosing(self.count.walk.positions().innermost(), to) {
                Ok(held) => held,
                Err(Refusal::Stuck(_)) => Held::Linear,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            let standing = match self.held_standing(in_tracked, enclosing, type_, mark, to) {
                Ok(standing) => standing.map(|(standing, _)| standing),
                Err(Refusal::Stuck(_)) => Some(Standing::Held {
                    type_,
                    mark,
                    inside: to.held_inside(in_tracked, enclosing),
                }),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            if let Some(standing) = standing {
                self.count.push(Event::EnterHeld { type_, mark, to });
                self.count.flow(standing);
                return Ok(());
            }
        }
        self.count.walk.positions_mut().enter_erased();
        Ok(())
    }

    fn found_here(&mut self, unknown: Unknown, type_: Value, found: FoundFor) -> Result<(), Wrong> {
        let Some(standing) = self.count.position_here().standing() else {
            return Ok(());
        };
        self.oblige(Obligation::Found {
            standing,
            type_,
            found,
            unknown,
        })
    }

    fn apart_begins(&mut self, where_asked: bool) -> Apart {
        let start = self.count.events.len() as u32;
        let record = self.count.new_record(where_asked);
        self.count.writing.push(record);
        Apart {
            record,
            start,
            opened: self.bracket_opens(),
        }
    }

    fn apart_ends(&mut self, apart: Apart) -> Option<Logged> {
        if !self.bracket_closes(apart.opened) {
            return None;
        }
        self.count.writing.pop();
        self.parts_closed();
        self.count.close(apart.record);
        Some(Logged {
            record: apart.record,
            start: apart.start,
            end: self.count.events.len() as u32,
        })
    }

    fn bound(&mut self, local: Local, mark: Option<Class>, inside: Option<u32>, field: u32) {
        self.bound_from(local, mark, (inside, field), None, None);
    }

    fn bound_to(&mut self, local: Local, mark: Option<Class>, entered: Entry) {
        self.bound_from(local, mark, (None, 0), None, entered.0);
    }

    // tidy(decides origin_constant): the maker: a binder the checker computes
    // tidy(decides positions_here): the binding logs whether it stands where the checker computes,
    // which the replay reads of it and not of where it stands
    fn bound_constant(&mut self, local: Local) {
        let place = self.count.walk.place();
        self.machine.values().set_origin(local, Origin::Constant);
        let refined = self.machine.region().refined();
        let computed = self.count.walk.positions().here().computed();
        self.count.log(Event::Bind {
            local,
            mark: None,
            inside: None,
            field: 0,
            value: None,
            place,
            refined,
            computed,
        });
    }

    fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry {
        if !self.count.walk.positions().counted() {
            self.count.walk.positions_mut().enter_erased();
            return Entry(None);
        }
        // Where the class of the type waits, the replay reads it.
        let computes = self.computes_of(type_, computes).unwrap_or(computes);
        let entry = Entry(Some(self.count.events.len() as u32));
        let place = self.count.walk.place();
        self.count.push(Event::EnterConstant {
            type_,
            value: None,
            computes,
            place,
            since: None,
        });
        self.count.flow(Standing::Constant {
            computes,
            type_: Some(type_),
        });
        entry
    }

    fn bound_out_of(
        &mut self,
        local: Local,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Value,
    ) {
        self.bound_from(local, mark, (inside, field), Some(from), None);
    }

    fn definition_computed(&mut self, value: Value, stood: bool) {
        if stood && !matches!(self.converting().static_called(value), Ok(Some(_))) {
            self.count.fault(FaultKind::StaticElsewhere, None, None);
        }
    }

    fn mention_local(&mut self, local: Local) -> Value {
        let place = self.count.walk.place();
        self.count.log(Event::Use { local, place });
        self.machine.region()[local].type_()
    }

    fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
        main: Option<Option<Global>>,
    ) -> FunctionMark {
        // A tracked function emits no code, so its type is `ghost` and a
        // position may erase it; yet a value of it is called where code
        // runs and moves tokens, so its body counts them wherever it
        // stands (`language/theory.md`, Three kinds of function). One
        // whose kind is not found yet is logged too, and the replay
        // erases its body where it is not tracked.
        let erased = self.count.walk.positions_mut().function_begins(kind);
        self.count.log(Event::Function {
            kind,
            framed,
            erased: erased > 0,
        });
        // A lambda captures; the function of a join point is code of the
        // one around it.
        let lambda = framed == Framed::Function;
        if lambda {
            self.count
                .lambda_begins(self.machine.region().locals_made(), kind);
        }
        // A join point is code of the function around it, and leaves
        // what it leaves; any other function is the body of `main` or
        // none.
        let around_main = if framed == Framed::Function {
            self.count.walk.enter_main(main)
        } else {
            self.count.walk.main()
        };
        FunctionMark {
            around_main,
            surely: self.count.acted,
            leans: self.count.leans.len() as u32,
            raised: self.raised(),
            lambda,
        }
    }

    fn value_ends_path(&mut self, type_: Value) {
        if matches!(
            self.converting().built(type_),
            Ok(luminus_rules_conversion::built::Built::Never)
        ) {
            self.count.log(Event::Unreached);
        }
    }

    fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong> {
        let place = self.count.walk.place();
        if self.count.declaring {
            self.count.push(Event::Oblige(obligation, place));
            return Ok(());
        }
        match self.judge_whole(obligation) {
            Ok(Some(None)) => Ok(()),
            Ok(Some(Some(kind))) => {
                self.count.faults.push(obligation.fault_at(place, kind));
                self.count.faults.logged_last();
                Ok(())
            }
            Ok(None) => {
                self.count.owed.push((obligation, place));
                Ok(())
            }
            Err(Refusal::Stuck(_)) => {
                self.count.push(Event::Oblige(obligation, place));
                Ok(())
            }
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    fn owed_since(&mut self, mark: Owing) -> Rule<Option<Unknown>> {
        if let Some(fault) = self.count.faults.since(mark.faults) {
            return Err(Wrong::Fault(fault.kind).into());
        }
        let waiting = self.count.events.get(mark.events..).unwrap_or_default();
        let owed = self.count.owed.get(mark.owed..).unwrap_or_default();
        let obligations: Vec<Obligation> = waiting
            .iter()
            .filter_map(|event| match event {
                Event::Oblige(obligation, _) => Some(*obligation),
                Event::Nothing
                | Event::Holding
                | Event::HoldsNothing
                | Event::EnterHeld { .. }
                | Event::EnterResult { .. }
                | Event::EnterConstant { .. }
                | Event::EnterSubject { .. }
                | Event::Leave
                | Event::Bind { .. }
                | Event::Use { .. }
                | Event::Begins
                | Event::MayNotEnd { .. }
                | Event::Front { .. }
                | Event::EndFront
                | Event::ErasedMention { .. }
                | Event::Copy { .. }
                | Event::Call { .. }
                | Event::Look { .. }
                | Event::Reason(_)
                | Event::Member(_)
                | Event::EndMember
                | Event::Leans { .. }
                | Event::Function { .. }
                | Event::EndFunction { .. }
                | Event::Branches
                | Event::Branch
                | Event::Unreached
                | Event::JoinEnds { .. }
                | Event::JoinCalled { .. }
                | Event::GivenBack { .. }
                | Event::Refine { .. }
                | Event::EndBranch { .. }
                | Event::EndBranches
                | Event::Part { .. } => None,
            })
            .chain(owed.iter().map(|(obligation, _)| *obligation))
            .collect();
        let mut waits = None;
        for obligation in obligations {
            match self.judge_whole(obligation) {
                Ok(Some(None)) => {}
                Ok(Some(Some(kind))) => return Err(Wrong::Fault(kind).into()),
                Ok(None) => {
                    return Err(Wrong::Given(luminus_rules_block_in_work::run::Given::Type).into());
                }
                Err(Refusal::Stuck(unknown)) => waits = waits.or(Some(unknown)),
                Err(refusal) => return Err(refusal),
            }
        }
        Ok(waits)
    }

    fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>> {
        let (found, not_final) = self.kind_judged(&binders, result);
        if let (Ok(kind), false) = (&found, not_final) {
            return Ok(Kinded::Is(*kind));
        }
        let unknown = self.writer.kind_unknown();
        self.kind_entry_made(unknown);
        let question = KindQuestion {
            unknown,
            binders,
            result,
            refined: self.converting().refinement(),
        };
        self.kind_kept(question, found, not_final)?;
        Ok(Kinded::Waits(unknown))
    }

    fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        let unknown = match kind {
            Kinded::Is(kind) => return Ok(kind),
            Kinded::Waits(unknown) => unknown,
        };
        match self.converting().kind_standing(unknown) {
            Some(luminus_values::value::Standing::Final(kind)) => Ok(kind),
            Some(luminus_values::value::Standing::Least(_)) | None => Err(Refusal::Stuck(unknown)),
        }
    }

    fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong> {
        match telescope.kind() {
            Some(kind) => Ok(Kinded::Is(kind)),
            None => {
                let closure = self.machine.region()[telescope.closure()];
                Ok(self.machine.shape(self.writer, closure)?.0)
            }
        }
    }

    fn kinds_owed(&mut self) -> Rule<()> {
        let mut owed = std::mem::take(&mut self.count.owed_kinds);
        // What the turns read of classes tells nothing to what is read
        // around them.
        let turns = self.answered(|check| -> Rule<()> {
            // A kind only rises, so each turn but the last raises one.
            for _ in 0..=owed.len() {
                let mut rose = false;
                for kind in &mut owed {
                    let found = check.converting().kind_found(
                        &kind.question.binders,
                        kind.question.result,
                        false,
                    )?;
                    if found != kind.now {
                        kind.now = found;
                        check.kind_stands(kind.question.unknown, found, false);
                        rose = true;
                    }
                }
                if !rose {
                    break;
                }
            }
            Ok(())
        });
        turns.value()?;
        for kind in owed {
            self.kind_stands(kind.question.unknown, kind.now, true);
        }
        Ok(())
    }

    fn began_taken(&mut self, began: &Began) -> Result<(), Wrong> {
        self.work.alive(began.2)?;
        match began.3 {
            BeganBy::Began(number)
                if self.count.begun.last().map(|(open, _)| *open) == Some(number) =>
            {
                self.count.begun.pop();
                Ok(())
            }
            BeganBy::Began(_) => Err(Wrong::Misplaced),
            BeganBy::Subject(None) => Ok(()),
            BeganBy::Subject(Some(event)) => match self.count.events.get(event as usize) {
                Some(Event::Nothing) => Ok(()),
                _ => Err(Wrong::Misplaced),
            },
        }
    }

    fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong> {
        for (obligation, at) in std::mem::take(&mut self.count.owed) {
            match self.judge(obligation) {
                Ok(None) => {}
                Ok(Some(kind)) => self.count.faults.push(obligation.fault_at(at, kind)),
                Err(Refusal::Stuck(_)) => {
                    self.count.faults.fault_at(at, FaultKind::Waits, None, None)
                }
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            }
        }
        Ok(self.count.faults.take_found())
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LogReadsForRules {
    /// Where the count stands in the source: the spot an event logged now
    /// blames. O(1).
    fn count_place(&self) -> Spot;

    /// Where the count stood at an entry made under a lambda, none for
    /// any other. The entries are kept in the order made, which is the
    /// order of their numbers. O(log the entries kept).
    fn entry_stood(&self, unknown: Unknown) -> Option<CountStood>;

    /// How many captures are noted: a point to take those noted after.
    /// O(1).
    fn captures_noted(&self) -> usize;

    /// The captures noted since `noted`. O(those).
    fn captures_since(&self, noted: usize) -> Vec<Capture>;

    /// Whether what was typed since a mark holds a call that is no term
    /// and is not bound: it gives a new value, it does where a member not
    /// decided yet is an action, or it is a term. O(1).
    #[must_use]
    fn verdict_since(&self, mark: Raised) -> Verdict;

    /// The members not decided yet that the calls typed since a mark
    /// lean on.
    #[must_use]
    fn undecided_since(&self, mark: Raised) -> &[Leaned];

    /// Whether the part walked now is the whole value of the definition
    /// in work. O(1).
    fn at_value_of_definition(&self) -> bool;

    /// Whether what is taken now is held by the definition in work
    /// (`holds.rs`): its value, or the result of the function that is
    /// its value, and what a branch or the end of a sequence there
    /// gives, which enter no position of their own. O(1).
    fn held_here(&self) -> bool;

    /// Marks the positions entered so far, for `hold_here`. O(1).
    fn positions_entered(&self) -> u32;

    /// Whether a mention of a local where the walk stands may be a
    /// capture (`captured`): a lambda is open around the walk and no type
    /// stands around. O(1).
    fn may_capture_here(&self) -> bool;

    /// How much the log holds where a walk begins, for `logged_since`.
    /// O(1).
    fn logged_so_far(&self) -> LoggedSoFar;

    /// What the walk begun at `before` left that a reader reads after it
    /// (`WalkLeft`). O(the lambdas it began).
    fn logged_since(&self, before: LoggedSoFar) -> WalkLeft;

    /// The position what is walked now stands in, for the stamp of a
    /// typed term. O(1).
    fn position(&self) -> Position;

    /// Where the next event of the log goes: a statement that binds a
    /// value takes it before it enters the position of the value.
    fn entry(&self) -> Entry;

    /// Whether a mention of the static cell stood at the value of a
    /// definition since the event `start`, the first of that value. O(1).
    fn static_at_value_since(&self, start: Option<u32>) -> bool;

    /// Whether a mention of the static cell stood at the value of a
    /// definition of what the log holds. O(1).
    fn static_at_value(&self) -> bool;

    /// The rule of a variable: it has the type of its binder, and it is
    /// used where it stands.
    /// Where the function in work is the body of `main`, the first thread
    /// its `Mask` names; none elsewhere, where nothing may be left.
    /// O(1).
    fn main_in_work(&self) -> Option<Option<Global>>;

    /// Whether a call here is compiled where its callee runs
    /// (`language/values.md`, Keys): it stands where code runs, which the
    /// positions around say. A value held `ghost` by the class of its type
    /// alone is no position where nothing is compiled. Nothing in the body
    /// of a tracked function or of a function the checker runs is
    /// compiled. A tracked callee, which emits no code, is told by where
    /// its arguments go (`Given::tracked_binder`). O(1).
    fn compiled_here(&self) -> bool;

    /// Whether a value the checker computed leaves its memory here
    /// (`language/values.md`, The checker's memory): it stands where it
    /// is counted, in code that runs or in a tracked function, whose
    /// tokens code takes, and in no computation of the checker. The one
    /// place that says where the checker's memory ends: an address or a
    /// token of it may stand only where this says no. O(1).
    fn leaves_the_checker(&self) -> bool;

    /// Where what a reading owes of classes stands now, to judge with
    /// `owed_since`. O(1).
    fn owing_now(&self) -> Owing;

    /// Whether a sequence that holds what may not end is walked, and
    /// whether a new value was named, since the member began: what its
    /// end reads. O(1).
    fn holding_and_new(&self) -> (bool, bool);

    /// Whether a bracket of a driver is open (`Driver`), or the check was
    /// put in the place of another inside one. O(1).
    fn bracket_open(&self) -> bool;
}

impl LogReadsForRules for CountKept {
    fn count_place(&self) -> Spot {
        self.walk.place()
    }

    fn entry_stood(&self, unknown: Unknown) -> Option<CountStood> {
        let stood = &self.entries_stood;
        stood
            .binary_search_by_key(&unknown.index(), |(made, _)| made.index())
            .ok()
            .map(|at| stood[at].1)
    }

    fn captures_noted(&self) -> usize {
        self.captures.len()
    }

    fn captures_since(&self, noted: usize) -> Vec<Capture> {
        self.captures.get(noted..).unwrap_or_default().to_vec()
    }

    fn verdict_since(&self, mark: Raised) -> Verdict {
        if self.new_values > mark.new {
            Verdict::NoTerm
        } else if self.undecided.len() as u32 > mark.undecided {
            Verdict::Undecided
        } else {
            Verdict::Term
        }
    }

    fn undecided_since(&self, mark: Raised) -> &[Leaned] {
        self.undecided
            .get(mark.undecided as usize..)
            .unwrap_or_default()
    }

    fn at_value_of_definition(&self) -> bool {
        self.definition == Some(self.walk.positions().depth())
    }

    fn held_here(&self) -> bool {
        if !self.walk.positions().counted() || self.walk.positions().in_tracked() {
            return false;
        }
        self.at_value_of_definition() || self.held.contains(&self.walk.positions().serial())
    }

    fn positions_entered(&self) -> u32 {
        self.walk.positions().serials()
    }

    fn may_capture_here(&self) -> bool {
        self.innermost_lambda().is_some() && !self.position_here().in_type()
    }

    fn logged_so_far(&self) -> LoggedSoFar {
        LoggedSoFar {
            events: self.events.len(),
            lambdas: self.lambdas.len(),
            captures: self.captures.len(),
        }
    }

    fn logged_since(&self, before: LoggedSoFar) -> WalkLeft {
        let waited = self
            .lambdas
            .get(before.lambdas..)
            .unwrap_or_default()
            .iter()
            .any(|lambda| lambda.waited);
        if self.events.len() != before.events || self.captures.len() != before.captures || waited {
            WalkLeft::Read
        } else {
            WalkLeft::Nothing
        }
    }

    fn position(&self) -> Position {
        if !self.walk.positions().counted() {
            return Position::Erased;
        }
        Position::Counted(self.walk.positions().serial())
    }

    fn entry(&self) -> Entry {
        Entry((self.walk.positions().counted()).then_some(self.events.len() as u32))
    }

    fn static_at_value_since(&self, start: Option<u32>) -> bool {
        let Some(start) = start else {
            return false;
        };
        self.statics_at_value.last().is_some_and(|&at| at > start)
    }

    fn static_at_value(&self) -> bool {
        !self.statics_at_value.is_empty()
    }

    fn main_in_work(&self) -> Option<Option<Global>> {
        self.walk.main()
    }

    fn compiled_here(&self) -> bool {
        self.position_here().compiled()
    }

    fn leaves_the_checker(&self) -> bool {
        self.position_here().leaves_the_checker()
    }

    fn owing_now(&self) -> Owing {
        Owing {
            faults: self.faults.count(),
            events: self.events.len(),
            owed: self.owed.len(),
        }
    }

    fn holding_and_new(&self) -> (bool, bool) {
        (self.sequences_holding > 0, self.new_values > 0)
    }

    fn bracket_open(&self) -> bool {
        self.brackets > 0 || self.replaced
    }
}
