//! What the walk asks of conversion where it stands (`Counting`): how
//! a value is held where it stands and by the position around, what a
//! part given in hand computes, the parts a walk taken up gave, and the
//! verdicts and kinds a statement owes, judged at once where they are
//! known and logged for the replay where they wait.
//!
//! Time: O(1) beside the classes, the kinds and the walks of types it
//! asks conversion, each of which says its own. Space: none beside the
//! events it logs.

use super::*;
use luminus_values::value::ValueForm;

impl<'s> Counting<'_, 's> {
    /// Says where a field of the branch entered last stands in the source,
    /// for what is said of its binder: a rule binds the fields before the
    /// driver is offered the branch, where the place in force is still
    /// that of what came before. O(the fields of the branch).
    pub fn field_stands_at(&mut self, field: u32, place: Spot) {
        let (first, count) = self.count.branch_fields;
        let end = (first + count).min(self.count.events.len() as u32);
        for event in &mut self.count.events[first as usize..end as usize] {
            if let Event::Bind {
                field: bound,
                place: at,
                ..
            } = event
                && *bound == field
            {
                *at = place;
                return;
            }
        }
    }
}

impl<'s> Counting<'_, 's> {
    /// A mark written inside a type, or at the head of a result, on
    /// `type_`: refused where it changes the class, judged at the replay
    /// where the class waits. It takes the mark as the reader of marks
    /// gave it, the one way to spend one.
    ///
    /// # Errors
    ///
    /// What the class refuses.
    pub fn mark_inside(&mut self, mark: MarkInside, type_: Value) -> Result<(), Wrong> {
        self.oblige(Obligation::Unchanged {
            mark: mark.0,
            type_,
        })
    }

    /// Says where the driver stands: the spot the count blames from
    /// here on, and where a site made from here on was made.
    pub fn at(&mut self, place: Spot) {
        self.count.walk.stand_at(place);
        self.work.stand_at(place);
    }

    /// Announces a part that a rule will be given once it is walked: the
    /// function of a call, the scrutinee of a `match`, a value a pattern
    /// opens or a field is read of. A subject no rule takes is nothing.
    pub fn subject(&mut self) -> Subject {
        let raised = self.raised();
        let attempt = self.work.attempt_now();
        if !self.count.walk.positions().counted() {
            return Subject(None, raised, attempt);
        }
        self.count.push(Event::Nothing);
        let event = self.count.events.len() as u32 - 1;
        self.count.subjects.push(event);
        Subject(Some(event), raised, attempt)
    }

    /// Says that what was typed since the part `began`, which leans on
    /// members not decided yet and holds no call that is no term, stands
    /// where it is: each member it leans on is leaned on at `spot`,
    /// refused where the end of the block finds it an action. O(those
    /// members).
    ///
    /// # Errors
    ///
    /// `NewValueInsideExpression` where a call that is no term was typed
    /// since: that one needs a name; `Misplaced` where the part began in
    /// an attempt given up.
    pub fn stands_leaning(&mut self, began: &Began, spot: Spot) -> Result<(), Wrong> {
        let mark = began.raised();
        self.work.alive(mark.attempt)?;
        if self.count.verdict_since(mark) == Verdict::NoTerm {
            return Err(Wrong::NewValueInsideExpression);
        }
        for member in self.count.undecided_since(mark).to_vec() {
            self.count.lean(member, spot);
        }
        self.count.bound_since(mark);
        Ok(())
    }

    /// Whether a local is a name the program holds where code runs: a
    /// value in hand (`language/memory.md`, Arrays), which `held` fills.
    ///
    /// # Errors
    ///
    /// What reading the class of its type refuses.
    pub fn in_hand(&mut self, local: Local) -> Result<bool, Refusal> {
        let (Origin::Bound(Holding::Held {
            mark,
            tracked: false,
        })
        | Origin::Field {
            holding:
                Holding::Held {
                    mark,
                    tracked: false,
                },
            ..
        }) = self.machine.region()[local].origin()
        else {
            return Ok(false);
        };
        let type_ = self.machine.region()[local].type_();
        Ok(matches!(
            self.converting()
                .held(mark, type_, luminus_rules_conversion::class::Held::Linear)?,
            luminus_rules_conversion::class::Held::Free
                | luminus_rules_conversion::class::Held::Linear
        ))
    }

    /// Whether a value of a type is one the program has in hand
    /// (`language/memory.md`, Forgetting), which `held` fills: a name
    /// held in the program, a field in the program of a value in hand, a
    /// tuple or a constructor whose fields in the program are in hand,
    /// numbers, lists written out of such values, or functions. A field
    /// held `ghost` asks nothing: it does not run, and `Filled` reads a
    /// value through its layout, where an erased field holds no cell
    /// (`.Erased`). A name bound to one of these is read through its
    /// value. O(the nodes read), in a loop.
    ///
    /// # Errors
    ///
    /// What reading the class of a type refuses.
    // tidy(decides type_of_waiting): the type of what a projection reads a field of
    // tidy(ends): the parts of a value, each made before the value that holds it, and
    // what a projection reads, made before it; what is forced on the way spends the machine's
    // steps
    pub fn in_hand_value(&mut self, value: Value, type_: Value) -> Result<bool, Refusal> {
        let mut work: ValuesTyped = vec![(value, type_)];
        while let Some((value, type_)) = work.pop() {
            let value = self.machine.force(self.writer, value)?;
            match value.as_it_stands_or_fault()? {
                ValueForm::Local(local) => {
                    if !self.in_hand(local)? {
                        return Ok(false);
                    }
                }
                // A function, and a type, which holds no cell.
                ValueForm::Function(_)
                | ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::TupleType(_) => {}
                ValueForm::Literal(literal) => {
                    if let Some((of, items)) = self.machine.region()[literal].list() {
                        let element = self.machine.region()[of]
                            .arguments()
                            .and_then(|given| self.machine.region().argument(given, 0))
                            .ok_or(Wrong::malformed())?;
                        match items {
                            ListItems::Each(items) => {
                                for position in 0..items.count() {
                                    let item = self.machine.region().argument(items, position);
                                    work.push((item.ok_or(Wrong::malformed())?, element));
                                }
                            }
                            ListItems::Repeated { item, .. } => work.push((item, element)),
                        }
                    }
                }
                ValueForm::Tuple(tuple) => {
                    let Some(closure) = self.converting().settled_head(type_)?.tuple_type() else {
                        return Ok(false);
                    };
                    let telescope = self.converting().telescope_of(closure)?;
                    let fields = self.machine.region()[tuple].fields();
                    self.fields_in_hand(telescope, fields, &mut work)?;
                }
                ValueForm::Rigid(_) | ValueForm::Constructed(_) => {
                    // A former applied is a type. A constructor holds the
                    // parameters of its former, then its fields. A call of
                    // a member with no body, as a `ghost` external, is none
                    // of these: what it gives names no value the program
                    // holds.
                    let Some(node) = self.machine.constructor_of(self.writer, value)? else {
                        let former = value
                            .as_it_stands_or_fault()?
                            .member_applied(self.machine.region())
                            .is_some_and(|member| {
                                self.machine
                                    .declaration(self.writer, member.global())
                                    .and_then(luminus_terms::Declaration::former)
                                    .is_some()
                            });
                        if former {
                            continue;
                        }
                        return Ok(false);
                    };
                    let Some(former) = self
                        .converting()
                        .settled_head(type_)?
                        .member_applied(self.machine.region())
                    else {
                        return Ok(false);
                    };
                    let (Some(telescope), _) =
                        self.converting().fields_of(former, node.mention())?
                    else {
                        continue;
                    };
                    self.fields_in_hand(telescope, node.fields(), &mut work)?;
                }
                ValueForm::Neutral(neutral) => {
                    let node = self.machine.region()[neutral];
                    let Some(_) = node
                        .elimination()
                        .and_then(crate::value::Elimination::projection)
                    else {
                        return Ok(false);
                    };
                    // A field in the program: of a type not erased.
                    if self.converting().held(None, type_, Held::Linear)? == Held::Ghost {
                        return Ok(false);
                    }
                    let of = match (node.of(), node.head()) {
                        (Some(of), _) => Value::neutral(of),
                        (None, crate::value::Head::Local(local)) => Value::local(local),
                        _ => return Ok(false),
                    };
                    let Some(of_type) = self.converting().type_of_waiting(of)? else {
                        return Ok(false);
                    };
                    work.push((of, of_type));
                }
                ValueForm::Unknown(_) | ValueForm::Suspended(_) | ValueForm::Over(_) => {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The fields of a tuple or a constructor, from the binder of the
    /// telescope given so far on, each with its type, onto `work`: those
    /// in the program, which are to be in hand.
    fn fields_in_hand(
        &mut self,
        mut telescope: Telescope,
        values: crate::value::Arguments,
        work: &mut ValuesTyped,
    ) -> Result<(), Refusal> {
        let closure = self.machine.region()[telescope.closure()];
        // The binders given before the first field, a constructor's
        // parameters, are no field.
        let first = telescope.given();
        while telescope.given() < telescope.count() {
            let position = telescope.given();
            let field = self
                .machine
                .region()
                .argument(values, position - first)
                .ok_or(Wrong::malformed())?;
            let type_ = self.converting().parameter(&telescope)?;
            let mark = self
                .machine
                .binder(self.writer, closure, position as usize)?
                .mark;
            if self.converting().held(mark, type_, Held::Linear)? != Held::Ghost {
                work.push((field, type_));
            }
            self.converting().give(&mut telescope, field)?;
        }
        Ok(())
    }

    /// Whether a local may be written where the walk stands
    /// (`language/syntax.md`, Blocks): where nothing is counted, nothing
    /// runs, so a write to a local bound where it is counted would change
    /// nothing after it. O(1).
    ///
    /// # Errors
    ///
    /// `ErasedWriteToOuter`.
    pub fn may_write(&self, local: Local) -> Result<(), Wrong> {
        if self.count.position_here().erased() && self.bound_where_counted(local) {
            return Err(Wrong::ErasedWriteToOuter);
        }
        Ok(())
    }

    #[must_use]
    pub fn bound_where_counted(&self, local: Local) -> bool {
        matches!(
            self.machine.region()[local].origin(),
            Origin::Bound(Holding::Held { .. })
                | Origin::Field {
                    holding: Holding::Held { .. },
                    ..
                }
                | Origin::Join { .. }
        )
    }

    /// How the value a part given `to` is a part of holds it, where the
    /// innermost position around stands so: a part a value is built of
    /// is held as that value is, and any other alone. The walk asks it as
    /// a rule enters the position, and the replay again where every class
    /// is known (`replay.rs`).
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    pub(super) fn enclosing(&mut self, around: Option<Standing>, to: Given) -> Rule<Held> {
        match around {
            // What the checker computes counts nothing of its parts, and
            // holds each as its class says.
            Some(Standing::Constant { .. }) | None => Ok(Held::Linear),
            Some(standing) if to.builds() => self.held_at(standing),
            Some(_) => Ok(Held::Linear),
        }
    }

    /// How a value given at a position that stands so is held, where it
    /// is not found from the value: `ghost` where the checker computes it,
    /// and alone where nothing says yet.
    pub(crate) fn held_at(&mut self, standing: Standing) -> Rule<Held> {
        match standing {
            Standing::Constant { .. } => Ok(Held::Ghost),
            Standing::Held {
                type_,
                mark,
                inside,
            } => self.converting().held(mark, type_, inside),
            Standing::Result { type_, inside } => self.converting().held(None, type_, inside),
            Standing::Untyped => Ok(Held::Linear),
        }
    }

    /// Where a part given `to` a binder of `type_` and `mark` stands, in
    /// a position where something is counted, inside a value held as
    /// `enclosing` says: none where nothing is counted of it, else the
    /// position it enters and how a value given there is held. A part of
    /// a value that is not held is not held either, and is counted: a
    /// call there runs. The walk asks it as a rule enters the position,
    /// and the replay again where every class is known (`replay.rs`). An
    /// argument is held as `held_given` says, which reads a `linear` mark
    /// the call refuses at this instance as none.
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    pub(crate) fn held_standing(
        &mut self,
        in_tracked: bool,
        enclosing: Held,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<Option<(Standing, Held)>> {
        let inside = to.held_inside(in_tracked, enclosing);
        let held = match to.is_argument() {
            true => self.converting().held_given(mark, type_, inside)?,
            false => self.converting().held(mark, type_, inside)?,
        };
        let unheld = to.builds() && enclosing == Held::Ghost;
        if held == Held::Ghost && to.erases_ghost(mark) && !unheld {
            return Ok(None);
        }
        Ok(Some((
            Standing::Held {
                type_,
                mark,
                inside,
            },
            held,
        )))
    }

    /// What a part the checker computes of a type computes: the value of
    /// a definition at the top level is computed where its type is
    /// `free`, and erased where it is `ghost` (`Computes::WhereFree`).
    ///
    /// # Errors
    ///
    /// What reading the class refuses, `Stuck` where it waits.
    pub(crate) fn computes_of(&mut self, type_: Value, computes: Computes) -> Rule<Computes> {
        Ok(match computes {
            Computes::WhereFree
                if self.converting().held(None, type_, Held::Linear)? == Held::Ghost =>
            {
                Computes::Never
            }
            other @ (Computes::Always
            | Computes::Meeting
            | Computes::UpToVariables
            | Computes::WhereFree
            | Computes::Never
            | Computes::Content) => other,
        })
    }

    /// How a value of `type_` given where the walk stands is held: one
    /// question of the position, for the rules and for a driver that
    /// chooses what to search for. Where nothing is counted it is held
    /// `ghost`; a value the checker computes is closed, and held so too.
    ///
    /// # Errors
    ///
    /// What reading the class of the type refuses, `Stuck` where it waits.
    pub fn value_held_here(&mut self, type_: Value) -> Rule<Held> {
        let standing = self.count.position_here().standing();
        self.value_held_at(standing, type_)
    }

    /// How a value of `type_` given at a position that stands so is held:
    /// none where nothing is counted.
    fn value_held_at(&mut self, standing: Option<Standing>, type_: Value) -> Rule<Held> {
        match standing {
            None | Some(Standing::Constant { .. }) => Ok(Held::Ghost),
            Some(Standing::Held {
                type_,
                mark,
                inside,
            }) => self.converting().held(mark, type_, inside),
            Some(Standing::Result { type_, inside }) => self.converting().held(None, type_, inside),
            Some(Standing::Untyped) => self.converting().held(None, type_, Held::Linear),
        }
    }

    /// The refusal of a value found for `unknown` where the program asks a
    /// value (`Obligation::Found`), where it is refused: one judged where
    /// it was made, or one the replay would judge, judged now. Whoever
    /// drives asks it where an unknown is still open at the end of a
    /// definition, where the replay of its statement never ran: the
    /// rules' refusal comes before saying that nothing fills it, which
    /// rests on it. O(the faults and the events of the log), on that path
    /// alone.
    ///
    /// # Errors
    ///
    /// What reading the class of the position's type refuses.
    pub fn found_refused(&mut self, unknown: Unknown) -> Rule<Option<Fault>> {
        if let Some(fault) = self.count.faults.about_found(unknown) {
            return Ok(Some(fault.clone()));
        }
        let owed = self.count.events.iter().find_map(|event| match *event {
            Event::Oblige(obligation @ Obligation::Found { unknown: of, .. }, place)
                if of == unknown =>
            {
                Some((obligation, place))
            }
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
            | Event::Oblige(..)
            | Event::Part { .. } => None,
        });
        let Some((obligation, place)) = owed else {
            return Ok(None);
        };
        let Some(kind) = self.judge(obligation)? else {
            return Ok(None);
        };
        Ok(Some(Fault {
            kind,
            local: None,
            path: Vec::new(),
            place,
            other: None,
            stuck: None,
            type_: obligation.type_(),
            found: Some(unknown),
        }))
    }

    /// Whether code runs where the walk stands, for a reader that decides
    /// it now and cannot owe it to the replay: what stands here is
    /// compiled as code (`Here::compiled_code`), and, in a function
    /// written inside a part the checker computes, the type of that part
    /// holds a code address (`Here::beside`), as the replay owes the body
    /// of such a function (`replay/compiled.rs`). O(1), and the walk of
    /// that type.
    ///
    /// # Errors
    ///
    /// The unknown that type waits on, and the bound of the check.
    pub fn code_runs_here(&mut self) -> Rule<bool> {
        let here = self.count.position_here();
        match here.beside() {
            Some(type_) if here.compiled_code() => self.holds_code(type_),
            Some(_) | None => Ok(here.compiled_code()),
        }
    }

    /// Says that the value of the statement in work holds what a walk
    /// taken up in it typed (`Check::resumed`), which the rules made: a
    /// call that is no term, or one that leans on a member not decided
    /// yet. Whoever drives says it where the walk stood in the statement
    /// in work and no statement was reserved for it.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the walk was taken up in an attempt given up.
    pub fn walk_gives(&mut self, gave: WalkGave) -> Result<(), Wrong> {
        self.work.alive(gave.attempt)?;
        self.count.walk_spent();
        let holds = Holds {
            verdict: gave.verdict,
            members: gave.members,
        };
        self.count.gives(&holds);
        Ok(())
    }

    /// Says that what a walk taken up typed stands nowhere, for `why`.
    ///
    /// # Errors
    ///
    /// `NewValueInsideExpression` where it is said a term and holds a call
    /// that is no term, or leans on a member not decided yet, where such a
    /// call may stand, which a statement would have to hold; `Misplaced` where the walk was taken
    /// up in an attempt given up.
    pub fn given_nowhere(&mut self, gave: WalkGave, why: Nowhere) -> Result<(), Wrong> {
        self.work.alive(gave.attempt)?;
        self.count.walk_spent();
        match (why, gave.verdict) {
            (Nowhere::Term, Verdict::Term) | (Nowhere::Jump, _) => Ok(()),
            (Nowhere::Term, _) if !gave.new_value_stands => Ok(()),
            (Nowhere::Term, Verdict::NoTerm | Verdict::Undecided) => {
                Err(Wrong::NewValueInsideExpression)
            }
        }
    }

    /// Where the walk of a part begins, asked before it is walked: a
    /// statement that binds it in front of the one in work reads its
    /// walk from there. O(1), and nothing is logged.
    pub fn began(&mut self) -> Began {
        self.count.begans += 1;
        let number = self.count.begans;
        self.count
            .begun
            .push((number, self.count.writing.len() as u32));
        Began(
            self.count.entry(),
            self.raised(),
            self.work.attempt_now(),
            BeganBy::Began(number),
        )
    }

    /// Ends the `Began`s made inside the records of parts that closed.
    /// O(those).
    pub(super) fn parts_closed(&mut self) {
        let writing = self.count.writing.len() as u32;
        while self
            .count
            .begun
            .last()
            .is_some_and(|(_, inside)| *inside > writing)
        {
            self.count.begun.pop();
        }
    }

    /// Takes a `Began` whose part is bound nowhere: it stands where it was
    /// walked. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` as `began_taken` refuses.
    pub fn began_unused(&mut self, began: Began) -> Result<(), Wrong> {
        self.began_taken(&began)
    }

    // tidy(decides positions_here): the binding logs whether it stands where the checker computes,
    // which the replay reads of it and not of where it stands
    pub(super) fn bound_from(
        &mut self,
        local: Local,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Option<Value>,
        value: Option<u32>,
    ) {
        let place = self.count.walk.place();
        let holding = if !self.count.walk.positions().counted() {
            Holding::Erased
        } else {
            Holding::Held {
                mark,
                tracked: self.count.walk.positions().in_tracked(),
            }
        };
        self.machine.values().set_origin(
            local,
            match from {
                Some(from) => Origin::Field { holding, from },
                None => Origin::Bound(holding),
            },
        );
        let refined = self.machine.region().refined();
        let computed = self.count.walk.positions().here().computed();
        self.count.log(Event::Bind {
            local,
            mark,
            inside,
            field,
            value,
            place,
            refined,
            computed,
        });
    }

    /// Marks where a statement of the sequence in work begins, for the
    /// statements a driver binds in front of it (`Check::in_front`): the replay
    /// keeps how many positions stand there. O(1).
    pub fn statement_depth(&mut self) -> StatementDepth {
        let raised = (self.count.new_values, self.count.undecided.len() as u32);
        if !self.count.walk.positions().counted() {
            return StatementDepth(
                None,
                self.count.walk.positions().erased_depth(),
                self.machine.region().locals_made(),
                raised,
            );
        }
        self.count.push(Event::Begins);
        let event = self.count.events.len() as u32 - 1;
        StatementDepth(Some(event), 0, self.machine.region().locals_made(), raised)
    }

    /// What an obligation refuses; none where the answer read a `type`
    /// that lacks constructors, and so is not final.
    pub(crate) fn judge_whole(
        &mut self,
        obligation: Obligation,
    ) -> Rule<Option<Option<FaultKind>>> {
        match self.answered(|check| check.judge(obligation)) {
            Answered::Final(judged) => Ok(Some(judged?)),
            Answered::NotFinal(_) => Ok(None),
        }
    }

    /// What a default of a binder of a callee that is not erased
    /// refuses: a binder that runs, and a token given one.
    fn default_refused(
        &mut self,
        mark: Option<Class>,
        type_: Value,
        given: bool,
    ) -> Rule<Option<FaultKind>> {
        Ok(match self.converting().held(mark, type_, Held::Linear)? {
            Held::Free | Held::Linear => Some(FaultKind::DefaultWhereItRuns),
            Held::Tracked if given => Some(FaultKind::DefaultWhereItRuns),
            Held::Tracked | Held::Ghost => None,
        })
    }

    // tidy(decides left_out_where_it_runs): the rules' refusal of a binder that runs, found
    pub(super) fn judge(&mut self, obligation: Obligation) -> Rule<Option<FaultKind>> {
        Ok(match obligation {
            Obligation::Found {
                standing,
                type_,
                found,
                ..
            } => match self.value_held_at(Some(standing), type_)? {
                Held::Free | Held::Linear => Some(match found {
                    FoundFor::Hole => FaultKind::HoleWhereItRuns,
                    FoundFor::LeftOut => FaultKind::LeftOutWhereItRuns,
                }),
                Held::Tracked | Held::Ghost => None,
            },
            Obligation::Fits { mark, type_ } => self.converting().class_of(type_)?.refuses(mark),
            Obligation::Unchanged { mark, type_ } => self
                .converting()
                .class_of(type_)?
                .changed_by(mark)
                .then_some(FaultKind::MarkInsideChangesClass),
            Obligation::Belongs { type_, sort } => {
                (!self.converting().class_of(type_)?.belongs(sort))
                    .then_some(FaultKind::ClassDoesNotBelong)
            }
            Obligation::NotCounted { type_ } => self
                .converting()
                .class_of(type_)?
                .known_used_once()
                .then_some(FaultKind::CountedInGhostFunction),
            Obligation::Copied { type_ } => self
                .converting()
                .class_of(type_)?
                .known_used_once()
                .then_some(FaultKind::ConstantUsedOnce),
            Obligation::Computed { type_ } => self
                .converting()
                .settled_head(type_)?
                .sort_parts()
                .map(|_| FaultKind::ConstantTypeOutOfPlace),
            Obligation::Defaulted {
                kind,
                mark,
                type_,
                given,
            } => match self.converting().kind_owed(kind)? {
                Kind::Erased => None,
                Kind::Runs | Kind::Tracked | Kind::Checked => {
                    self.default_refused(mark, type_, given)?
                }
            },
            Obligation::DefaultedField {
                result,
                mark,
                type_,
                given,
            } => {
                let class = self.converting().class_of(result)?;
                if class.in_program == luminus_rules_conversion::class::Answer::No
                    && class.used_once == luminus_rules_conversion::class::Answer::No
                {
                    None
                } else {
                    self.default_refused(mark, type_, given)?
                }
            }
            // The walk first: the class of a function type costs its
            // nesting, and is asked only of a type that holds one.
            Obligation::Unchosen { kind, mark, type_ } => (self.converting().kind_owed(kind)?
                == Kind::Runs
                && self.holds_chosen(type_)?
                && self.converting().held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::ChosenInProgram),
            Obligation::NoOpened { mark, type_ } => (self.holds_opened(type_)?
                && self.converting().held(mark, type_, Held::Linear)? != Held::Ghost)
                .then_some(FaultKind::OpenedPassed),
            Obligation::InProgram { type_ } => (self.converting().class_of(type_)?.in_program
                == luminus_rules_conversion::class::Answer::No)
                .then_some(FaultKind::ClassDoesNotBelong),
            Obligation::Unbuilt {
                former,
                number,
                constructor,
            } => (self
                .converting()
                .constructor_built(former, number, constructor)?
                != luminus_rules_conversion::built::Built::Never)
                .then_some(FaultKind::BranchOwed),
            Obligation::CalledThrough { value } => {
                let forced = self.machine.force(self.writer, value)?;
                if let Some(unknown) = self.machine.flexible(forced) {
                    return Err(Refusal::Stuck(unknown));
                }
                // A member not decided yet is decided in the rules'
                // run, which states every one: it answers there.
                match self.known(value, &mut Vec::new())? {
                    luminus_rules_block_in_work::entries::Verdict::Term
                    | luminus_rules_block_in_work::entries::Verdict::Undecided => None,
                    luminus_rules_block_in_work::entries::Verdict::NoTerm => {
                        Some(FaultKind::CalledThroughNotKnown)
                    }
                }
            }
        })
    }

    /// The kind found for binders and a result, each `type` that lacks
    /// constructors at the least class, and whether one was read.
    pub(super) fn kind_judged(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
    ) -> (Rule<Kind>, bool) {
        let found = self.answered(|check| check.converting().kind_found(binders, result, true));
        let not_final = !found.is_final();
        (found.value(), not_final)
    }

    pub(super) fn kind_kept(
        &mut self,
        question: KindQuestion,
        found: Rule<Kind>,
        not_final: bool,
    ) -> Rule<()> {
        match found {
            Err(Refusal::Stuck(on)) => self.kind_waits_on(question, on),
            Err(wrong) => return Err(wrong),
            Ok(kind) if not_final => {
                self.kind_stands(question.unknown, kind, false);
                self.count.owed_kinds.push(OwedKind {
                    question,
                    now: kind,
                });
            }
            Ok(kind) => self.kind_stands(question.unknown, kind, true),
        }
        Ok(())
    }

    /// Asks a kind again, now that the unknown it waited on is solved,
    /// under the refinement it was asked under.
    ///
    /// # Errors
    ///
    /// What `kind_found` refuses.
    pub fn kind_asked(&mut self, question: KindQuestion) -> Rule<()> {
        self.refined_as(question.refined, |check| {
            let (found, not_final) = check.kind_judged(&question.binders, question.result);
            check.kind_kept(question, found, not_final)
        })
    }

    /// The unknown the verdict of a call through a function type waits
    /// on, if it does: its kind (`kind_waits`), and where it runs the
    /// class of a binder or of the result, which says whether a call
    /// takes or gives a value used once (`takes_or_gives_used_once`). A
    /// driver asks before the rule of a call, and keeps its step where it
    /// waits. O(the binders).
    ///
    /// # Errors
    ///
    /// The bound of the check, and what reading the binders refuses.
    pub fn verdict_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        if let Some(unknown) = self.kind_waits(type_)? {
            return Ok(Some(unknown));
        }
        let runs = match self.converting().telescope(type_) {
            Ok(telescope) => self
                .converting()
                .telescope_kind(&telescope)
                .map(|kind| kind == Kind::Runs),
            Err(refusal) => Err(refusal),
        };
        // This question names the wait, which is its answer; what is no
        // function type is the rule's to refuse.
        let read = match runs {
            Ok(true) => self
                .converting()
                .takes_or_gives_used_once(type_)
                .map(|_| ()),
            Ok(false) => Ok(()),
            Err(refusal) => Err(refusal),
        };
        match read {
            Ok(()) => Ok(None),
            Err(Refusal::Stuck(unknown)) => Ok(Some(unknown)),
            Err(Refusal::Wrong(Wrong::NotAFunction) | Refusal::Differs(Wrong::NotAFunction, _)) => {
                Ok(None)
            }
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// The unknown the kind of a function type waits on, if it does: a
    /// driver asks before a rule that branches on the kind, and keeps
    /// its step where it waits.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    fn kind_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        // The unknown at the head is one the kind waits on: this question
        // names the wait, which is its answer.
        let settled = match self.converting().settled_head(type_) {
            Ok(settled) => settled,
            Err(Refusal::Stuck(unknown)) => return Ok(Some(unknown)),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        };
        let Some(closure) = settled.function_type() else {
            return Ok(None);
        };
        let closure = self.machine.region()[closure];
        Ok(match self.converting().kind_now(closure)? {
            Kinding::Waits(unknown) => Some(unknown),
            Kinding::Is(_) | Kinding::Least(..) => None,
        })
    }
}
