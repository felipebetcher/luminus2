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
//! **What the kernel checks.** Each logged place is covered by one the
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

use luminus_terms::{Declaration, Holds, Member, Read, Target};

use crate::rules::check::Check;
use crate::rules::count::Spot;
use crate::rules::evaluate::State;
use crate::rules::run::{Part, Run, Wrong};
use crate::rules::typed::{Typed, Writing};
use crate::rules::value::{Global, Value};
use luminus_structures::{Map, Set};

/// What a value holds below a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Below {
    Nothing,
    /// Something strictly below it, and not all of it.
    Under,
    /// All of it: a prefix of the path holds what may not end.
    Whole,
}

/// What a value holds that may not end: places of its fields, each
/// what a definition holds below a path of its own, of its value, or,
/// where `applied`, of the result of the function it is. A constructor
/// and a tuple put what their fields hold under each field, a field of
/// the value takes what is under it, and a binding gives what is under a
/// field to its name and is a mention of what the value is whole.
#[derive(Clone, Debug, Default)]
pub(crate) struct Holding {
    places: Vec<Place>,
}

impl Holding {
    /// What a value holds that is one of several: what any holds.
    pub(crate) fn joined(held: Vec<Holding>) -> Option<Box<Holding>> {
        let places: Vec<Place> = held.into_iter().flat_map(|held| held.places).collect();
        (!places.is_empty()).then(|| Box::new(Holding { places }))
    }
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
type PartRead<U> = (Value<U>, Value<U>);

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

/// The places of the definitions of the block in work not stated yet,
/// that a question reads in place of none.
pub type Candidates = Map<Member, Vec<Holds>>;

impl<'s, U: Copy + Eq + Ord + std::hash::Hash + std::fmt::Debug> State<'s, U> {
    /// What a definition holds below `path`, reading the places of the
    /// block in work not stated yet from `candidates`. One stack of
    /// questions, each a definition, a path and whether only something
    /// at all is asked; a question met again adds nothing.
    pub(crate) fn below<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        (global, path): (Global, &[u32]),
        candidates: &Candidates,
    ) -> Below {
        let mut found = Below::Nothing;
        let mut seen: Set<(u32, Member, Vec<u32>, bool)> = Set::default();
        let mut questions = vec![(global, path.to_vec(), false)];
        while let Some((global, path, any)) = questions.pop() {
            if !seen.insert((global.source.0, global.member, path.clone(), any)) {
                continue;
            }
            let (places, closed) = match self.block_of(global) {
                None => match run.root().termination(global.member) {
                    Some(termination) => (termination.holds.to_vec(), Some(termination.closed)),
                    None => (
                        candidates.get(&global.member).cloned().unwrap_or_default(),
                        None,
                    ),
                },
                Some(block) => {
                    self.read_of(block, global.member, crate::rules::run::Part::Kind);
                    match block.termination(global.member) {
                        Some(termination) => (termination.holds.to_vec(), Some(termination.closed)),
                        None => (Vec::new(), None),
                    }
                }
            };
            for place in places {
                let shared = place.at.len().min(path.len());
                if place.at[..shared] != path[..shared] {
                    continue;
                }
                let covers = place.at.len() <= path.len();
                match place.through {
                    None if covers && !any => return Below::Whole,
                    None => found = found.max(Below::Under),
                    Some((target, from)) => {
                        let next = self.resolve_in(run, global.source, target);
                        // A path that grows names a definition whose
                        // cycle was whole before; one that does not is
                        // read as holding all, which only refuses.
                        if !from.is_empty() && covers && next.source == global.source {
                            let earlier = match self.block_of(next) {
                                None => run.root().termination(next.member),
                                Some(block) => {
                                    self.read_of(block, next.member, crate::rules::run::Part::Kind);
                                    block.termination(next.member)
                                }
                            }
                            .map(|termination| termination.closed);
                            if earlier.is_none() || closed.is_none() || earlier >= closed {
                                if any {
                                    found = found.max(Below::Under);
                                    continue;
                                }
                                return Below::Whole;
                            }
                        }
                        match covers {
                            true => {
                                let mut asked = from.to_vec();
                                asked.extend_from_slice(&path[place.at.len()..]);
                                questions.push((next, asked, any));
                            }
                            false => questions.push((next, from.to_vec(), true)),
                        }
                    }
                }
            }
        }
        found
    }

    /// Whether a definition may not end: its whole value holds what may
    /// not end. Such a definition never unfolds.
    pub(crate) fn not_ending<R: Run<'s, Unknown = U>>(&mut self, run: &R, global: Global) -> bool {
        self.below(run, (global, &[]), &Candidates::default()) == Below::Whole
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether the places a definition of the block in work holds are
    /// not stated yet: one of the cycle in work of a run that writes the
    /// block. The kernel's run reads every one as the block states it.
    fn places_unknown(&mut self, global: Global) -> bool {
        <R::Writing as Writing>::WRITES
            && self.state.block_of(global).is_none()
            && self.run.root().termination(global.member).is_none()
            && matches!(
                self.state.declaration(&self.run, global, Part::Kind),
                Some(Declaration::Definition { .. } | Declaration::Declared { .. })
            )
    }

    /// Whether a place holds anything, or may: one not stated yet.
    fn place_holds(&mut self, place: &Place) -> bool {
        self.places_unknown(place.global)
            || self.state.below(
                &self.run,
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
            })
        })
    }

    /// What the call of a part gives, of what the part holds: the result
    /// of the function it is. A call through a field that holds a
    /// function is a mention of what the field holds, where it runs.
    pub(crate) fn call_holds(
        &mut self,
        holding: Option<Box<Holding>>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let Some(mut holding) = holding else {
            return Ok(None);
        };
        // A function whose whole result holds what may not end does not
        // end: the call is a mention of it where it stands.
        let mut ends = true;
        for place in &holding.places {
            if place.applied {
                ends = false;
            } else if self.places_unknown(place.global) {
                self.ask(
                    place.clone(),
                    HeldWhere::Called {
                        ends: self.count.erased > 0 || self.count.tracked > 0,
                    },
                );
            } else {
                ends &= self.state.below(
                    &self.run,
                    (place.global, &place.path),
                    &Candidates::default(),
                ) != Below::Whole;
            }
        }
        if !ends {
            self.holding_taken(*holding, None)?;
            return Ok(None);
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
        let Some(holding) = holding else {
            return Ok(None);
        };
        let mut under = Vec::new();
        for mut place in holding.places {
            match place.at.first() {
                Some(&first) if first == field => {
                    place.at.remove(0);
                    under.push(place);
                }
                Some(_) => {}
                None if !place.applied => {
                    let whole = Holding {
                        places: vec![place],
                    };
                    self.holding_taken(whole, None)?;
                }
                None => {
                    place.path.push(field);
                    if self.place_holds(&place) {
                        under.push(place);
                    }
                }
            }
        }
        Ok((!under.is_empty()).then(|| Box::new(Holding { places: under })))
    }

    /// What a value built of `fields` holds: what each field holds,
    /// under it.
    pub(crate) fn built_holds(
        fields: impl IntoIterator<Item = (u32, Option<Box<Holding>>)>,
    ) -> Option<Box<Holding>> {
        let mut places = Vec::new();
        for (field, holding) in fields {
            for mut place in holding.into_iter().flat_map(|holding| holding.places) {
                place.at.insert(0, field);
                places.push(place);
            }
        }
        (!places.is_empty()).then(|| Box::new(Holding { places }))
    }

    /// A part that holds what may not end, taken where it stands.
    pub(crate) fn part_holds_taken(&mut self, part: &Typed<R::Unknown>) -> Result<(), Wrong> {
        match part.holding() {
            Some(holding) => {
                let holding = holding.clone();
                let whole = self.value(part)?;
                self.holding_taken(holding, Some((part.type_(), whole)))
            }
            None => Ok(()),
        }
    }

    /// `of` is the type and the value of the part, a record whose fields
    /// a path may pass, read where code has to end.
    fn holding_taken(
        &mut self,
        holding: Holding,
        of: Option<PartRead<R::Unknown>>,
    ) -> Result<(), Wrong> {
        let member = self.member_in_work().map(|(member, _)| member);
        let held = self.held_here();
        let ends = self.count.erased > 0 || self.count.tracked > 0;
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
                self.ask(place, at);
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
                self.holds_here(member, place.at, through);
            } else {
                mentioned = true;
            }
        }
        if mentioned {
            self.holds_here(member, Vec::new(), None);
        }
        Ok(())
    }

    /// Asks what a place holds of the run that writes the block, when the
    /// cycle of its definition closes.
    fn ask(&mut self, place: Place, at: HeldWhere) {
        if let Some((member, _)) = self.member_in_work() {
            let at_place = self.count.place;
            self.recursion.asked.push(HoldsQuestion {
                member,
                of: place.global.member,
                path: place.path,
                applied: place.applied,
                at,
                place: at_place,
            });
        }
    }

    /// Whether what a place at the part itself holds reaches past the
    /// fields of `never`, the count of the fields of the record it is
    /// and those never called where code has to end: a path through one
    /// of those, first below the part, counts for nothing there.
    fn holds_past(&mut self, place: &Place, (count, never): &(u32, Vec<u32>)) -> bool {
        let candidates = Candidates::default();
        match self
            .state
            .below(&self.run, (place.global, &place.path), &candidates)
        {
            Below::Nothing => false,
            Below::Whole => true,
            Below::Under => (0..*count)
                .filter(|field| !never.contains(field))
                .any(|field| {
                    let mut path = place.path.clone();
                    path.push(field);
                    self.state
                        .below(&self.run, (place.global, &path), &candidates)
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
        type_: Value<R::Unknown>,
        whole: Value<R::Unknown>,
    ) -> Result<Option<(u32, Vec<u32>)>, Wrong> {
        let Ok(record) = self.record_or_refuse(type_) else {
            return Ok(None);
        };
        let count = record.fields();
        let declared = match record.constructor.map(|constructor| constructor.global()) {
            // The walk reads the constructor's type as well as which it is.
            Some(constructor) => match self
                .state
                .declaration(&self.run, constructor, Part::Kind)
                .and(self.state.declaration(&self.run, constructor, Part::Type))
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
                    None => declared_function(self.run.root(), term, position),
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
    /// work holds: refused where code has to end.
    fn holds_here(
        &mut self,
        member: Option<Member>,
        at: Vec<u32>,
        through: Option<(Target, Box<[u32]>)>,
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
        self.may_not_end_here();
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

impl<'s, R: Run<'s>> Check<'s, R> {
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
        let root = self.run.root();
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

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What a member of the block in work holds below `path`, reading
    /// those not stated yet from `candidates`: for the run that writes
    /// the block, when a cycle closes.
    pub fn holds_below(&mut self, member: Member, path: &[u32], candidates: &Candidates) -> Below {
        let root = self.state.root;
        let global = self.state.resolve(&self.run, root, Target::Own(member));
        self.state.below(&self.run, (global, path), candidates)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A part bound to a name. What it holds in its fields is the
    /// name's, and stands where the name is taken, as the value of a
    /// binding is read where its name is ("followed through the values
    /// that hold it"). What it is whole, a function that may not end or
    /// a value that does not end, is a mention where the binding stands:
    /// a mention is enough, and a local holds no field it is under.
    pub(crate) fn holds_bound(
        &mut self,
        part: &mut Typed<R::Unknown>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        let Some(holding) = part.holding_taken() else {
            return Ok(None);
        };
        let (mut whole, mut under) = (Vec::new(), Vec::new());
        for place in holding.places {
            let is_whole = place.at.is_empty()
                && (!place.applied
                    || (!self.places_unknown(place.global)
                        && self.state.below(
                            &self.run,
                            (place.global, &place.path),
                            &Candidates::default(),
                        ) == Below::Whole));
            match is_whole {
                true => whole.push(place),
                false => under.push(place),
            }
        }
        if !whole.is_empty() {
            self.holding_taken(Holding { places: whole }, None)?;
        }
        Ok((!under.is_empty()).then(|| Box::new(Holding { places: under })))
    }

    /// Gives a binding what its value held.
    pub(crate) fn local_holds(&mut self, local: Value<R::Unknown>, holding: Option<Box<Holding>>) {
        if let (Value::Local(local), Some(holding)) = (local, holding) {
            let region = &mut self.state.region;
            region.locals[local.0].holding = Some(region.holdings.len() as u32);
            region.holdings.push(*holding);
        }
    }

    /// What a mention of a local holds: what its value held.
    pub(crate) fn local_holding(
        &self,
        local: crate::rules::value::Local<R::Unknown>,
    ) -> Option<Box<Holding>> {
        let region = &self.state.region;
        let index = region.locals[local.0].holding?;
        Some(Box::new(region.holdings[index as usize].clone()))
    }
}
