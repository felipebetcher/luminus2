//! What may not end, followed through a record (`language/syntax.md`,
//! Termination, In a record).
//!
//! **What a definition states.** A definition states where its value, or
//! the result of the function it is, holds what may not end
//! (`luminus_terms::Holds`): at a path of fields, everything below it,
//! or what another definition holds below a path of its own. The paths a
//! definition holds are then a regular set written as a grammar whose
//! words are fields, as the access graphs of Khedker, Sanyal and Karkare
//! ("Heap reference analysis using access graphs", TOPLAS 2007) write
//! the unbounded paths a heap is reached by. A definition may not end
//! where its whole value is held: then it never unfolds.
//!
//! **What a body logs.** A mention of a definition that holds something
//! gives a part that carries it (`Holding`); a call of it gives its
//! result, and a projection of a field narrows the path, or drops it
//! where no path stated passes the field. A binding gives its name what
//! the value holds under its fields, and what the value is whole, a
//! function that may not end, is a mention where the binding stands
//! (`holds_bound`). Whoever takes the part says
//! where it stands: a field of what the definition in work holds logs
//! the path there through the definition mentioned; an argument of a
//! former stands; anywhere else the part is a mention of all it holds,
//! so the definition in work may not end, and where code has to end it
//! is refused (LUS5003). A field declared of a function type that runs
//! and takes or gives a value used once is never called where code has
//! to end, so a path through it counts for nothing there.
//!
//! **A part walked later.** The part a walk taken up later gives is not
//! there when the unknown that stands for it is taken, so that unknown
//! holds what the part will hold (`Pending`): each step the value goes
//! through on the way, a field read or a call, is kept with where it
//! stood (`TakenAt`), and where it is taken a slot of the log is kept for
//! what may not end there. Once the walk gives the part
//! (`Check::fill_unknown`), what it holds goes through those steps and is
//! taken where the unknown was, as if the part had stood there. So what
//! may not end is neither lost nor taken as a mention where it was held.
//! A walk whose part is never given, its unknown solved by something
//! else and the walk never taken up, would leave what was taken pending
//! nowhere: the block is refused where it ends (`walk_not_given`).
//!
//! **What the rules check.** Each logged place is covered by one the
//! definition states: a stated path is a prefix of it, with everything
//! below it, or the same path through the same definition. Stating more
//! only refuses more of what reads the definition, so no rank is needed.
//! A stated path through a definition below a path that is not empty
//! names one whose cycle was whole before, so no reading of the grammar
//! makes a path longer around a cycle.
//!
//! Time: a question of what a definition holds below a path walks the
//! places of the definitions it reaches once for each suffix of the
//! path, O(places × path); a definition that holds nothing answers in
//! O(1). Space: the places walked.

use luminus_terms::{Declaration, Holds, Member, Read, Target, Unknown};
pub use luminus_values::holds::{Below, Candidates};

use crate::rules::check::Check;
use crate::rules::count::Spot;
use crate::rules::run::Wrong;
use crate::rules::typed::Typed;
use crate::rules::value::{Global, Value};

/// What a value holds that may not end: places of its fields, each
/// what a definition holds below a path of its own, of its value, or,
/// where `applied`, of the result of the function it is. A constructor
/// and a tuple put what their fields hold under each field, a field of
/// the value takes what is under it, and a binding gives what is under a
/// field to its name and is a mention of what the value is whole.
#[derive(Clone, Debug, Default)]
pub(crate) struct Holding {
    places: Vec<Place>,
    pending: Vec<Pending>,
}

impl Holding {
    /// What a value holds that is one of several: what any holds.
    pub(crate) fn joined(held: Vec<Holding>) -> Option<Box<Holding>> {
        let mut joined = Holding::default();
        for held in held {
            joined.places.extend(held.places);
            joined.pending.extend(held.pending);
        }
        joined.boxed()
    }

    /// The holding, none where it holds nothing.
    fn boxed(self) -> Option<Box<Holding>> {
        (!self.places.is_empty() || !self.pending.is_empty()).then(|| Box::new(self))
    }

    /// What the part a walk taken up later gives holds, for the unknown
    /// that stands for it until then.
    pub(crate) fn of_walk(unknown: Unknown) -> Box<Holding> {
        Box::new(Holding {
            places: Vec::new(),
            pending: vec![Pending {
                unknown,
                at: Vec::new(),
                steps: Vec::new(),
            }],
        })
    }
}

/// What the part an unknown stands for holds, which a walk taken up later
/// gives: the steps its value went through, then the fields `at` of the
/// value it stands in. A field read under `at` takes the first field off
/// it; every other step is kept, and only while `at` is empty, so the
/// steps come first.
#[derive(Clone, Debug)]
struct Pending {
    unknown: Unknown,
    at: Vec<u32>,
    steps: Vec<Step>,
}

/// A step the value of a part walked later went through, with where it
/// stood.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// A field of it read.
    Field(u32, TakenAt),
    /// It was called.
    Called(TakenAt),
    /// It was bound to a name, which holds what is under its fields.
    Under,
    /// It was bound to a name: what it is whole is a mention where the
    /// binding stands.
    Whole,
}

/// Where what a part holds was taken, or went through a step, as the
/// taking reads it: the definition in work, whether the part was held
/// there, whether code has to end there, the spot, and the slot of the
/// log kept for what may not end there where it is said later.
#[derive(Clone, Copy, Debug)]
struct TakenAt {
    member: Option<Member>,
    held: bool,
    ends: bool,
    place: Spot,
    later: Option<Option<u32>>,
}

/// A holding of a part walked later taken before the walk gave the part:
/// what the part will hold, where it was taken, and how.
#[derive(Clone, Debug)]
pub(crate) struct PendingTaken {
    pending: Pending,
    at: TakenAt,
    how: Taking,
}

/// How a holding of a part walked later was taken.
#[derive(Clone, Copy, Debug)]
enum Taking {
    /// Where the part stands, with the type and the value of the part
    /// taken, whose fields a path may pass.
    Taken(Option<PartRead>),
    /// Given to a binder the type of the callee calls through: what it
    /// holds has to end.
    CalledThrough,
}

#[derive(Clone, Debug)]
struct Place {
    at: Vec<u32>,
    target: Target,
    global: Global,
    path: Vec<u32>,
    applied: bool,
}

/// Where a part stood whose definition's places were not stated yet: a
/// definition of the cycle in work of the run that writes the block,
/// asked when the cycle closes.
#[derive(Clone, Debug)]
pub struct HoldsQuestion {
    /// The definition in work.
    pub member: Member,
    /// The definition mentioned, of the block in work.
    pub of: Member,
    pub path: Vec<u32>,
    pub applied: bool,
    pub at: HeldWhere,
    pub place: Spot,
}

/// The type and the value of a part that is taken.
type PartRead = (Value, Value);

/// Where a part asked of stood.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeldWhere {
    /// A field of what the definition in work holds, at this path.
    Held(Vec<u32>),
    /// Where code runs: a mention of all it holds.
    Runs,
    /// Where code has to end.
    Ends,
    /// A call of the function: it does not end where the function's
    /// whole result holds what may not end. `ends` says code has to end
    /// where the call stands.
    Called { ends: bool },
}

impl<'s> Check<'s> {
    /// Whether the places a definition of the block in work holds are
    /// not stated yet: one of the cycle in work.
    fn places_unknown(&mut self, global: Global) -> bool {
        self.state.block_of(global).is_none()
            && self.work.termination(global.member()).is_none()
            && matches!(
                self.state.declaration(&self.work, global),
                Some(Declaration::Definition { .. } | Declaration::Declared { .. })
            )
    }

    /// Whether a place holds anything, or may: one not stated yet.
    fn place_holds(&mut self, place: &Place) -> bool {
        self.places_unknown(place.global)
            || self.state.below(
                &self.work,
                (place.global, &place.path),
                &Candidates::default(),
            ) != Below::Nothing
    }

    /// What a mention of a member holds: what its value or the result of
    /// its function holds, where it holds anything or that is not known
    /// yet.
    pub(crate) fn mention_holds(
        &mut self,
        target: Target,
        global: Global,
        function: bool,
    ) -> Option<Box<Holding>> {
        let place = Place {
            at: Vec::new(),
            target,
            global,
            path: Vec::new(),
            applied: !function,
        };
        self.place_holds(&place).then(|| {
            Box::new(Holding {
                places: vec![place],
                pending: Vec::new(),
            })
        })
    }

    /// Where the walk stands now, for what is taken or goes through a
    /// step here; `later` keeps a slot of the log for what may not end
    /// here, said once a walk taken up later gives the part.
    fn taken_here(&mut self, later: bool) -> TakenAt {
        let ends = self.count.erased > 0 || self.count.tracked > 0;
        let slot = (later && self.count.erased == 0).then(|| {
            self.count.push(crate::rules::count::Event::Holding);
            self.count.events.len() as u32 - 1
        });
        TakenAt {
            member: self.member_in_work().map(|(member, _)| member),
            held: self.held_here(),
            ends,
            place: self.count.place,
            later: later.then_some(slot),
        }
    }

    /// What the call of a part gives, of what the part holds: the result
    /// of the function it is. A call through a field that holds a
    /// function is a mention of what the field holds, where it runs.
    pub(crate) fn call_holds(
        &mut self,
        holding: Option<Box<Holding>>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let pending = holding
            .as_ref()
            .is_some_and(|holding| !holding.pending.is_empty());
        let at = self.taken_here(pending);
        self.call_holds_at(holding, &at)
    }

    fn call_holds_at(
        &mut self,
        holding: Option<Box<Holding>>,
        taken: &TakenAt,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let Some(mut holding) = holding else {
            return Ok(None);
        };
        for pending in &mut holding.pending {
            pending.steps.push(Step::Called(*taken));
        }
        // A function whose whole result holds what may not end does not
        // end: the call is a mention of it where it stands.
        let mut ends = true;
        for place in &holding.places {
            if place.applied {
                ends = false;
            } else if self.places_unknown(place.global) {
                self.ask(place.clone(), HeldWhere::Called { ends: taken.ends }, taken);
            } else {
                ends &= self.state.below(
                    &self.work,
                    (place.global, &place.path),
                    &Candidates::default(),
                ) != Below::Whole;
            }
        }
        if !ends {
            let places = std::mem::take(&mut holding.places);
            let whole = Holding {
                places,
                pending: Vec::new(),
            };
            self.holding_taken_at(whole, None, taken)?;
            return Ok(holding.boxed());
        }
        for place in &mut holding.places {
            place.applied = true;
        }
        Ok(Some(holding))
    }

    /// What a field of a part gives, of what the part holds: what is
    /// under the field, and nothing where no path stated passes it.
    pub(crate) fn field_holds(
        &mut self,
        holding: Option<Box<Holding>>,
        field: u32,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let pending = holding
            .as_ref()
            .is_some_and(|holding| holding.pending.iter().any(|pending| pending.at.is_empty()));
        let at = self.taken_here(pending);
        self.field_holds_at(holding, field, &at)
    }

    fn field_holds_at(
        &mut self,
        holding: Option<Box<Holding>>,
        field: u32,
        taken: &TakenAt,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let Some(holding) = holding else {
            return Ok(None);
        };
        let mut under = Holding::default();
        for mut pending in holding.pending {
            match pending.at.first() {
                Some(&first) if first == field => {
                    pending.at.remove(0);
                    under.pending.push(pending);
                }
                Some(_) => {}
                None => {
                    pending.steps.push(Step::Field(field, *taken));
                    under.pending.push(pending);
                }
            }
        }
        for mut place in holding.places {
            match place.at.first() {
                Some(&first) if first == field => {
                    place.at.remove(0);
                    under.places.push(place);
                }
                Some(_) => {}
                None if !place.applied => {
                    let whole = Holding {
                        places: vec![place],
                        pending: Vec::new(),
                    };
                    self.holding_taken_at(whole, None, taken)?;
                }
                None => {
                    place.path.push(field);
                    if self.place_holds(&place) {
                        under.places.push(place);
                    }
                }
            }
        }
        Ok(under.boxed())
    }

    /// What a value built of `fields` holds: what each field holds,
    /// under it.
    pub(crate) fn built_holds(
        fields: impl IntoIterator<Item = (u32, Option<Box<Holding>>)>,
    ) -> Option<Box<Holding>> {
        let mut built = Holding::default();
        for (field, holding) in fields {
            let Some(holding) = holding else {
                continue;
            };
            for mut place in holding.places {
                place.at.insert(0, field);
                built.places.push(place);
            }
            for mut pending in holding.pending {
                pending.at.insert(0, field);
                built.pending.push(pending);
            }
        }
        built.boxed()
    }

    /// A part that holds what may not end, taken where it stands.
    pub(crate) fn part_holds_taken(&mut self, part: &Typed) -> Result<(), Wrong> {
        match part.holding() {
            Some(holding) => {
                let holding = holding.clone();
                let whole = self.value(part)?;
                let of = Some((part.type_(), whole));
                let pending = !holding.pending.is_empty();
                let at = self.taken_here(pending);
                self.holding_taken_at(holding, of, &at)
            }
            None => Ok(()),
        }
    }

    /// `of` is the type and the value of the part, a record whose fields
    /// a path may pass, read where code has to end. What a part walked
    /// later will hold is kept, taken where `taken` stood once the walk
    /// gives the part (`pending_given`).
    fn holding_taken_at(
        &mut self,
        holding: Holding,
        of: Option<PartRead>,
        taken: &TakenAt,
    ) -> Result<(), Wrong> {
        for pending in holding.pending {
            let kept = PendingTaken {
                pending,
                at: *taken,
                how: Taking::Taken(of),
            };
            self.pending_taken(kept)?;
        }
        let (member, held, ends) = (taken.member, taken.held, taken.ends);
        let never = match (ends, held, of) {
            (true, false, Some((type_, whole))) => self.fields_never_called(type_, whole)?,
            _ => None,
        };
        let mut mentioned = false;
        for place in holding.places {
            // Where code has to end, a field never called there holds
            // nothing that counts.
            if let (Some((_, never)), Some(first)) = (&never, place.at.first())
                && never.contains(first)
            {
                continue;
            }
            if self.places_unknown(place.global) {
                let at = match () {
                    () if held => HeldWhere::Held(place.at.clone()),
                    () if ends => HeldWhere::Ends,
                    () => HeldWhere::Runs,
                };
                self.ask(place, at, taken);
                continue;
            }
            let counts = match (held, place.at.is_empty(), &never) {
                (false, true, Some(never)) => self.holds_past(&place, never),
                _ => self.place_holds(&place),
            };
            if !counts {
                continue;
            }
            if held {
                let through = place
                    .applied
                    .then(|| (place.target, place.path.into_boxed_slice()));
                self.holds_here(member, place.at, through, taken);
            } else {
                mentioned = true;
            }
        }
        if mentioned {
            self.holds_here(member, Vec::new(), None, taken);
        }
        Ok(())
    }

    /// Asks what a place holds of the run that writes the block, when the
    /// cycle of its definition closes.
    fn ask(&mut self, place: Place, at: HeldWhere, taken: &TakenAt) {
        if let Some(member) = taken.member {
            self.recursion.asked.push(HoldsQuestion {
                member,
                of: place.global.member(),
                path: place.path,
                applied: place.applied,
                at,
                place: taken.place,
            });
        }
    }

    /// Keeps what a part walked later will hold, taken where `taken`
    /// stood; where the walk gave its part already, it is taken now.
    fn pending_taken(&mut self, kept: PendingTaken) -> Result<(), Wrong> {
        let unknown = kept.pending.unknown;
        match self
            .recursion
            .walks_gave
            .iter()
            .rev()
            .find(|(given, _)| *given == unknown)
        {
            Some((_, holding)) => {
                let holding = holding.clone();
                self.pending_resolved(kept, holding)
            }
            None => {
                self.recursion.pending_taken.push(kept);
                Ok(())
            }
        }
    }

    /// What the part a walk taken up later gave holds, for the unknown
    /// that stood for it: each holding of the unknown taken so far goes
    /// through its steps and is taken where it was taken, and one taken
    /// later is taken at once. O(the holdings of the unknown taken and
    /// their steps).
    pub(crate) fn pending_given(
        &mut self,
        unknown: Unknown,
        holding: Option<Box<Holding>>,
    ) -> Result<(), Wrong> {
        // A part holds nothing of the unknown that stands for it.
        let holding = holding.and_then(|mut holding| {
            holding.pending.retain(|pending| pending.unknown != unknown);
            holding.boxed()
        });
        self.recursion.walks_gave.push((unknown, holding.clone()));
        let (taken, waiting): (Vec<PendingTaken>, Vec<PendingTaken>) =
            std::mem::take(&mut self.recursion.pending_taken)
                .into_iter()
                .partition(|kept| kept.pending.unknown == unknown);
        self.recursion.pending_taken = waiting;
        for kept in taken {
            self.pending_resolved(kept, holding.clone())?;
        }
        Ok(())
    }

    /// A holding of a part walked later, once the part is given: what it
    /// holds goes through the steps, under the fields of the value it
    /// stands in, and is taken where the unknown was.
    fn pending_resolved(
        &mut self,
        kept: PendingTaken,
        holding: Option<Box<Holding>>,
    ) -> Result<(), Wrong> {
        let PendingTaken { pending, at, how } = kept;
        let mut holding = holding;
        let mut slots = vec![at];
        for step in pending.steps {
            if let Step::Field(_, taken) | Step::Called(taken) = step {
                slots.push(taken);
            }
            holding = match step {
                Step::Field(field, taken) => self.field_holds_at(holding, field, &taken)?,
                Step::Called(taken) => self.call_holds_at(holding, &taken)?,
                Step::Under => holding.and_then(|holding| self.split_bound(*holding).1),
                Step::Whole => holding.and_then(|holding| self.split_bound(*holding).0),
            };
        }
        for field in pending.at.iter().rev() {
            holding = Self::built_holds([(*field, holding)]);
        }
        match (holding, how) {
            (Some(holding), Taking::Taken(of)) => self.holding_taken_at(*holding, of, &at)?,
            (Some(_), Taking::CalledThrough) => {
                let place = std::mem::replace(&mut self.count.place, at.place);
                self.called_through_may_not_end();
                self.count.place = place;
            }
            (None, _) => {}
        }
        // A slot where nothing may not end is said nothing, and the
        // replay reads past it.
        for taken in slots {
            if let Some(Some(slot)) = taken.later
                && let Some(event) = self.count.events.get_mut(slot as usize)
                && matches!(event, crate::rules::count::Event::Holding)
            {
                *event = crate::rules::count::Event::HoldsNothing;
            }
        }
        Ok(())
    }

    /// The first unknown that stands for a part whose walk never gave the
    /// part, where the block ends: what the part holds was taken as
    /// pending (`pending_taken`), and would be taken nowhere. One whose
    /// entry was given up stands in no term. O(the walks of the block).
    pub(crate) fn walk_not_given(&self) -> Option<Unknown> {
        let gave: luminus_structures::Set<Unknown> = self
            .recursion
            .walks_gave
            .iter()
            .map(|(unknown, _)| *unknown)
            .collect();
        let waiting = self.recursion.walks_waiting.iter().copied();
        let pending = self
            .recursion
            .pending_taken
            .iter()
            .map(|kept| kept.pending.unknown);
        waiting
            .chain(pending)
            .find(|unknown| !gave.contains(unknown) && !self.entry_given_up(*unknown))
    }

    /// A part given to a binder the type of the callee calls through: it
    /// has to end, so it is refused where it holds what may not end, and
    /// where it is a part walked later, once the walk gives it.
    pub(crate) fn given_called_through(&mut self, part: &Typed) -> Result<(), Wrong> {
        let Some(holding) = part.holding() else {
            return Ok(());
        };
        if !holding.places.is_empty() {
            self.called_through_may_not_end();
            return Ok(());
        }
        let at = self.taken_here(false);
        for pending in holding.pending.clone() {
            let kept = PendingTaken {
                pending,
                at,
                how: Taking::CalledThrough,
            };
            self.pending_taken(kept)?;
        }
        Ok(())
    }

    /// Whether what a place at the part itself holds reaches past the
    /// fields of `never`, the count of the fields of the record it is
    /// and those never called where code has to end: a path through one
    /// of those, first below the part, counts for nothing there.
    fn holds_past(&mut self, place: &Place, (count, never): &(u32, Vec<u32>)) -> bool {
        let candidates = Candidates::default();
        match self
            .state
            .below(&self.work, (place.global, &place.path), &candidates)
        {
            Below::Nothing => false,
            Below::Whole => true,
            Below::Under => (0..*count)
                .filter(|field| !never.contains(field))
                .any(|field| {
                    let mut path = place.path.clone();
                    path.push(field);
                    self.state
                        .below(&self.work, (place.global, &path), &candidates)
                        != Below::Nothing
                }),
        }
    }

    /// The count of the fields of a record, and those declared of a
    /// function type that runs and takes or gives a value used once,
    /// whose calls are no terms and never stand where code has to end
    /// (`language/syntax.md`, In a record). A field of a `type` is read
    /// as its constructor declares it, so one of a parameter type is no
    /// such field. None for a type that is no record.
    fn fields_never_called(
        &mut self,
        type_: Value,
        whole: Value,
    ) -> Result<Option<(u32, Vec<u32>)>, Wrong> {
        let Ok(record) = self.record_or_refuse(type_) else {
            return Ok(None);
        };
        let count = record.fields();
        let declared = match record.constructor.map(|constructor| constructor.global()) {
            // The walk reads the constructor's type as well as which it is.
            Some(constructor) => match self
                .state
                .declaration(&self.work, constructor)
                .and(self.state.declaration(&self.work, constructor))
            {
                Some(Declaration::Constructor { type_, .. }) => Some((constructor, type_)),
                _ => return Ok(None),
            },
            None => None,
        };
        let mut never = Vec::new();
        for field in 0..count {
            if let Some((constructor, term)) = declared {
                let position = (record.parameters + field) as usize;
                let function = match self.state.block_of(constructor) {
                    None => declared_function(&self.work, term, position),
                    Some(block) => declared_function(&**block, term, position),
                };
                if !function {
                    continue;
                }
            }
            let Ok((_, field_type)) = self.field_type(type_, whole, field) else {
                continue;
            };
            if matches!(self.weak_head(field_type), Ok(Value::FunctionType(_)))
                && self.takes_or_gives_used_once(field_type).unwrap_or(false)
            {
                never.push(field);
            }
        }
        Ok(Some((count, never)))
    }

    /// What may not end stands here, at `at` of what the definition in
    /// work holds: refused where code has to end. Where `taken` stood
    /// before a walk taken up later gave the part, it is said in the slot
    /// of the log kept there.
    fn holds_here(
        &mut self,
        member: Option<Member>,
        at: Vec<u32>,
        through: Option<(Target, Box<[u32]>)>,
        taken: &TakenAt,
    ) {
        if let Some(member) = member {
            self.recursion.not_ending.push((
                member,
                Holds {
                    at: at.into_boxed_slice(),
                    through,
                },
            ));
        }
        match taken.later {
            None => self.may_not_end_here(),
            Some(_) if taken.ends => {
                let place = std::mem::replace(&mut self.count.place, taken.place);
                self.fault(crate::rules::count::FaultKind::MayNotEndErased, None, None);
                self.count.place = place;
            }
            Some(slot) => {
                if let Some(slot) = slot
                    && let Some(event) = self.count.events.get_mut(slot as usize)
                {
                    *event = crate::rules::count::Event::MayNotEnd { place: taken.place };
                }
            }
        }
    }
}

/// Whether the binder at `position` of a function type is declared of a
/// function type.
fn declared_function(reader: &impl Read, term: luminus_terms::Term, position: usize) -> bool {
    let luminus_terms::Form::FunctionType { binders, .. } = reader.form(term) else {
        return false;
    };
    position < binders.len()
        && matches!(
            reader.form(binders.get(position).type_),
            luminus_terms::Form::FunctionType { .. }
        )
}

impl<'s> Check<'s> {
    /// What a definition of the block in work states it holds against
    /// what its body logged: each place logged is covered by one stated,
    /// a prefix of its path with everything below, or the same path
    /// through the same definition and path. A stated path through a
    /// definition of this block below a path that is not empty names
    /// one whose cycle was whole before. O(logged × stated).
    ///
    /// # Errors
    ///
    /// `MayNotEnd` where a place logged is not stated, `Malformed` where
    /// a path stated would grow around a cycle.
    pub(crate) fn stated_holds(
        &mut self,
        member: Member,
        logged: &[(Member, Holds)],
    ) -> Result<(), Wrong> {
        let root = &self.work;
        let Some(termination) = root.termination(member) else {
            return match logged.iter().any(|(of, _)| *of == member) {
                true => Err(Wrong::MayNotEnd),
                false => Ok(()),
            };
        };
        for place in &termination.holds {
            if let Some((Target::Own(other), from)) = &place.through
                && !from.is_empty()
                && root
                    .termination(*other)
                    .is_none_or(|other| other.closed >= termination.closed)
            {
                return Err(Wrong::Malformed);
            }
        }
        for (_, logged) in logged.iter().filter(|(of, _)| *of == member) {
            let covered = termination.holds.iter().any(|stated| {
                logged.at.starts_with(&stated.at)
                    && (stated.through.is_none()
                        || (stated.at == logged.at && stated.through == logged.through))
            });
            if !covered {
                return Err(Wrong::MayNotEnd);
            }
        }
        Ok(())
    }
}

impl<'s> Check<'s> {
    /// What a member of the block in work holds below `path`, reading
    /// those not stated yet from `candidates`: for the run that writes
    /// the block, when a cycle closes.
    pub fn holds_below(&mut self, member: Member, path: &[u32], candidates: &Candidates) -> Below {
        let root = self.state.root();
        let global = self.state.resolve(&self.work, root, Target::Own(member));
        self.state.below(&self.work, (global, path), candidates)
    }
}

impl<'s> Check<'s> {
    /// A part bound to a name. What it holds in its fields is the
    /// name's, and stands where the name is taken, as the value of a
    /// binding is read where its name is ("followed through the values
    /// that hold it"). What it is whole, a function that may not end or
    /// a value that does not end, is a mention where the binding stands:
    /// a mention is enough, and a local holds no field it is under.
    pub(crate) fn holds_bound(&mut self, part: &mut Typed) -> Result<Option<Box<Holding>>, Wrong> {
        let Some(holding) = part.holding_taken() else {
            return Ok(None);
        };
        let pending = holding.pending.iter().any(|pending| pending.at.is_empty());
        let taken = self.taken_here(pending);
        let (whole, under) = self.split_bound(*holding);
        if let Some(whole) = whole {
            self.holding_taken_at(*whole, None, &taken)?;
        }
        Ok(under)
    }

    /// What a value bound to a name holds, as what it is whole, a mention
    /// where the binding stands, and what is under its fields, the
    /// name's. Of a part walked later, that is known once the walk gives
    /// it, so each side keeps it with the step that takes its side.
    fn split_bound(&mut self, holding: Holding) -> (Option<Box<Holding>>, Option<Box<Holding>>) {
        let (mut whole, mut under) = (Holding::default(), Holding::default());
        for place in holding.places {
            let is_whole = place.at.is_empty()
                && (!place.applied
                    || (!self.places_unknown(place.global)
                        && self.state.below(
                            &self.work,
                            (place.global, &place.path),
                            &Candidates::default(),
                        ) == Below::Whole));
            match is_whole {
                true => whole.places.push(place),
                false => under.places.push(place),
            }
        }
        for pending in holding.pending {
            if pending.at.is_empty() {
                let mut wholly = pending.clone();
                wholly.steps.push(Step::Whole);
                whole.pending.push(wholly);
                let mut partly = pending;
                partly.steps.push(Step::Under);
                under.pending.push(partly);
            } else {
                under.pending.push(pending);
            }
        }
        (whole.boxed(), under.boxed())
    }

    /// Gives a binding what its value held.
    pub(crate) fn local_holds(&mut self, local: Value, holding: Option<Box<Holding>>) {
        if let (Value::Local(local), Some(holding)) = (local, holding) {
            self.state
                .region_mut()
                .set_holding(local, self.memos.holdings.len() as u32);
            self.memos.holdings.push(*holding);
        }
    }

    /// What a mention of a local holds: what its value held.
    pub(crate) fn local_holding(&self, local: crate::rules::value::Local) -> Option<Box<Holding>> {
        let index = self.state.region()[local].holding()?;
        Some(Box::new(self.memos.holdings[index as usize].clone()))
    }
}
