//! The open entries of the block in work (`compiler/architecture.md`,
//! Unknowns): an unknown is an entry of the context that may be given a
//! value once.
//!
//! The table is the kernel's, one row at the index of each unknown the
//! writer made: the type of the entry, a value of its scope, and the
//! environment of the scope it was made in; or the kind of a function
//! type not found yet, which has a kind for its value and no type; or an
//! entry made in an attempt given up, which nothing may give a value or
//! read again. The depth of the scope is the builder's
//! (`TermBuilder::unknown_depth`) and the value once given is the
//! builder's (`TermBuilder::solution`): each is held once.
//!
//! The precedents hold a metavariable so. Matita's `metasenv` entry is a
//! context and a type, and its `substitution` entry a context, a body and
//! a type (`ng_kernel/nCic.ml`), given to the kernel as data, which never
//! assigns. Sixty's `Entry` is `Unsolved type` or `Solved term type`, one
//! table by index (`src/Elaboration/Meta.hs`). Gundry, McBride and
//! McKinna keep `α : T` and `α := v : T` in the ordered context, which
//! only grows. Ours is read in its scope's own environment, so its type
//! is not closed over the locals.
//!
//! An open entry is given its value once, by one function
//! (`Check::give_entry`). The value's type is shown where a rule typed it: a
//! part, the binding of a statement, an entry made at the same type
//! (`Showing`), read in O(1). Where nothing did, as for a value
//! conversion met and quote wrote, the kernel's driver checks it against
//! the entry's type in the entry's scope, asked aside; a check that waits
//! on another open entry gives nothing and says what it waits on, so no
//! value stands whose type no kernel function showed. The raise makes its
//! entry given at once, of the type of what typed its term (`give_part`).
//! What a checkpoint given up made is given up, and what it gave is taken
//! back, so what is known only grows outside an attempt.
//!
//! The scope of an entry is its environment, and no record beside it.
//! A local the writer binds keeps the level of its binder
//! (`Check::bind_local`), and a frame how many values stand outside it,
//! so a local is in a scope where the value of the environment at its
//! level is the local, and one scope goes on from another where it holds
//! the other's innermost value at its level. A binder entered again is
//! the same frame, so a walk taken up in a scope that closed reads it as
//! it was.
//!
//! Time: O(1) to make, read or give up a row, and to give a value whose
//! type was shown; a value checked costs the check of the term; a
//! checkpoint given up costs the rows made and the values given since.
//! Whether a local is in a scope costs the frames inside the one that
//! holds its level: the binding forms nested between the two.
//! Space: two words and a tag a row.

use luminus_terms::{Kind, Read as _, Term};

use crate::rules::action::{Leaned, Verdict};
use crate::rules::check::Check;
use crate::rules::run::{Given, Refusal, Run, Wrong};
use crate::rules::typed::Work;
use crate::rules::value::{Environment, Value};

/// What indexes the table: an unknown of the writer, or the unknown of a
/// frozen block, of which there is none.
pub trait Numbered: Copy {
    /// Its place among the unknowns of the block in work.
    fn number(self) -> usize;
}

impl Numbered for luminus_terms::Unknown {
    fn number(self) -> usize {
        self.index()
    }
}

impl Numbered for luminus_terms::Never {
    fn number(self) -> usize {
        match self {}
    }
}

/// A row of the table.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Entry<U> {
    /// An entry of a type, of the scope whose environment this is.
    Of {
        type_: Value<U>,
        environment: Environment,
    },
    /// The kind of a function type not found yet (`count.rs`, `kind_of`):
    /// the kind found so far is the builder's (`Work::kind_found`),
    /// and `last` says it is final, not the least so far of a function
    /// type that reads a `type` of the block that lacks constructors.
    Kind { last: bool },
    /// Made in an attempt given up: its type was a value of the attempt,
    /// released with it.
    GivenUp,
}

/// What shows that a term given to an entry is of the entry's type
/// (`Check::give_entry`). Anyone may show nothing, or a part, which only
/// a rule makes; only the kernel says a type a rule gave the term.
#[derive(Clone, Copy)]
pub struct Showing<'a, U>(Shows<'a, U>);

#[derive(Clone, Copy)]
enum Shows<'a, U> {
    /// Nothing: the kernel's driver checks the term.
    Nothing,
    /// A part a rule typed, at the entry's type in the entry's scope.
    Part(&'a crate::rules::typed::Typed<U>),
    /// The type a rule gave the term, which the entry was made at: the
    /// binding of a statement, or another entry made at that type.
    Type(Value<U>),
}

impl<'a, U> Showing<'a, U> {
    /// Nothing shows the type: the term is checked.
    #[must_use]
    pub fn nothing() -> Self {
        Self(Shows::Nothing)
    }

    /// A part a rule typed at the entry's type, in the entry's scope.
    #[must_use]
    pub fn part(part: &'a crate::rules::typed::Typed<U>) -> Self {
        Self(Shows::Part(part))
    }

    /// The type a rule of the kernel gave the term.
    pub(crate) fn of_type(type_: Value<U>) -> Self {
        Self(Shows::Type(type_))
    }
}

/// The open entries of the block in work, and those given a value since
/// the outermost checkpoint open.
pub(crate) struct Entries<U> {
    rows: Vec<Entry<U>>,
    /// How many rows are of a type and given no value.
    open: usize,
    /// The entries given a value while a checkpoint is open, in the
    /// order given: giving it up takes each value back.
    given: Vec<U>,
    /// The entries given a value since the driver last took them, in the
    /// order given (`Check::take_given`): what waits on each wakes.
    told: Vec<U>,
    /// The kinds found while a checkpoint is open, each with what it
    /// stood for before: giving it up writes each back.
    kinds_found: Vec<(U, Option<(Kind, bool)>)>,
    /// The questions of a kind that wait on an open entry since the
    /// driver last took them, in the order asked (`Check::take_kinds_waiting`).
    kinds_waiting: Vec<KindWaits<U>>,
    /// The values a node states that could not be written yet, each with
    /// the entry written in its place, since the driver last took them,
    /// in the order kept (`Check::take_stated_waiting`).
    stated_waiting: Vec<StatedWaits<U>>,
    /// What the part of each statement reserved in front gave, by the
    /// entry that stands for the statement's value, given with that value
    /// (`settle_reserved`) and taken back with it.
    verdicts: luminus_structures::Map<U, (Verdict, Vec<Leaned<U>>)>,
    /// The entries made since the driver last took them, in the order
    /// made (`Check::take_made`). No checkpoint takes one back: an entry
    /// an attempt gave up keeps its number.
    made: Vec<Made<U>>,
}

/// An entry the kernel made, told to the driver (`Check::take_made`):
/// how, where the driver stood (`Check::at`), and the refinement in
/// force there.
#[derive(Clone, Copy, Debug)]
pub struct Made<U> {
    pub unknown: U,
    pub as_: MadeAs<U>,
    pub spot: crate::rules::count::Spot,
    pub refined: Option<crate::rules::value::Refinement<U>>,
}

/// Why the kernel made an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MadeAs<U> {
    /// In the scope now, for a node a rule writes: what the end of its
    /// statement must see given.
    Here,
    /// In the scope of another entry, at the type of one of a deeper
    /// scope (quote's restriction).
    Beside(U),
    /// To stand for a part written under fewer binders, given its value
    /// at once (the raise).
    Raised,
    /// For the kind of a function type not found yet.
    Kind,
}

/// A question of the kind of a function type that waits on an open
/// entry: asked again once that one is given its value
/// (`Check::kind_asked`), under the refinement it was asked under.
#[derive(Clone, Debug)]
pub struct KindWaits<U> {
    pub question: crate::rules::run::KindQuestion<U>,
    pub on: U,
    pub refined: Option<crate::rules::value::Refinement<U>>,
}

/// A value a node states that could not be written yet, which waits on
/// an open entry: the entry written in its place is to be the value,
/// compared by the driver once that one is given its value
/// (`Check::stated_value`), under the refinement it was kept under.
#[derive(Clone, Copy, Debug)]
pub struct StatedWaits<U> {
    /// The entry written in the value's place.
    pub entry: U,
    /// The value of the entry where it was written.
    pub written: Value<U>,
    /// The value the node states.
    pub value: Value<U>,
    pub on: U,
    pub refined: Option<crate::rules::value::Refinement<U>>,
}

/// Where the table stood at a checkpoint.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EntriesMark {
    rows: usize,
    given: usize,
    told: usize,
    kinds_found: usize,
    kinds_waiting: usize,
    stated_waiting: usize,
}

impl<U: Numbered + Eq + std::hash::Hash> Entries<U> {
    pub(crate) fn new() -> Self {
        Self {
            rows: Vec::new(),
            open: 0,
            given: Vec::new(),
            told: Vec::new(),
            kinds_found: Vec::new(),
            kinds_waiting: Vec::new(),
            stated_waiting: Vec::new(),
            verdicts: luminus_structures::Map::new(),
            made: Vec::new(),
        }
    }

    /// Makes the row of an entry. A number the writer gave no row is
    /// none: no open entry. O(1), amortized.
    pub(crate) fn make(&mut self, unknown: U, entry: Entry<U>) {
        let at = unknown.number();
        if self.rows.len() <= at {
            self.rows.resize(at + 1, Entry::GivenUp);
        }
        if matches!(entry, Entry::Of { .. }) {
            self.open += 1;
        }
        self.rows[at] = entry;
    }

    /// How many rows the table holds: one past the last entry made.
    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    /// The row of an entry; given up where the table made none. O(1).
    pub(crate) fn row(&self, unknown: U) -> Entry<U> {
        self.rows
            .get(unknown.number())
            .copied()
            .unwrap_or(Entry::GivenUp)
    }

    /// The type of an entry of a type. O(1).
    pub(crate) fn type_of(&self, unknown: U) -> Option<Value<U>> {
        match self.row(unknown) {
            Entry::Of { type_, .. } => Some(type_),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// The environment of the scope of an entry of a type. O(1).
    pub(crate) fn environment(&self, unknown: U) -> Option<Environment> {
        match self.row(unknown) {
            Entry::Of { environment, .. } => Some(environment),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// Gives up an open entry: nothing will give it a value. O(1).
    pub(crate) fn give_up(&mut self, unknown: U) {
        self.open -= 1;
        self.rows[unknown.number()] = Entry::GivenUp;
    }

    /// Notes an entry given a value, for a checkpoint open to take back
    /// and for the driver to take.
    pub(crate) fn note_given(&mut self, unknown: U, attempts: u32) {
        self.open -= 1;
        if attempts > 0 {
            self.given.push(unknown);
        }
        self.told.push(unknown);
    }

    pub(crate) fn mark(&self) -> EntriesMark {
        EntriesMark {
            rows: self.rows.len(),
            given: self.given.len(),
            told: self.told.len(),
            kinds_found: self.kinds_found.len(),
            kinds_waiting: self.kinds_waiting.len(),
            stated_waiting: self.stated_waiting.len(),
        }
    }

    /// Gives back, newest first, the entries given since a mark, whose
    /// values `take_back` takes, and gives up the rows made since: one
    /// made and given since is open no more either way. What the driver
    /// was not told of them it is never told; what it took inside the
    /// attempt it takes back itself.
    pub(crate) fn back<'s>(
        &mut self,
        mark: EntriesMark,
        work: &mut impl crate::rules::typed::Work<'s, Unknown = U>,
    ) {
        self.told.truncate(mark.told);
        self.kinds_waiting.truncate(mark.kinds_waiting);
        self.stated_waiting.truncate(mark.stated_waiting);
        for (unknown, before) in self.kinds_found.drain(mark.kinds_found..).rev() {
            work.find_kind(unknown, before.map(|(kind, _)| kind));
            if let Some(Entry::Kind { last }) = self.rows.get_mut(unknown.number()) {
                *last = before.is_some_and(|(_, last)| last);
            }
        }
        for unknown in self.given.drain(mark.given..).rev() {
            work.take_back(unknown);
            self.verdicts.remove(&unknown);
            self.open += 1;
        }
        let made = mark.rows.min(self.rows.len());
        for row in &mut self.rows[made..] {
            if matches!(row, Entry::Of { .. }) {
                self.open -= 1;
            }
            *row = Entry::GivenUp;
        }
    }

    /// Forgets the entries given once no checkpoint is open: no attempt
    /// can take them back.
    pub(crate) fn settled(&mut self) {
        self.given.clear();
        self.kinds_found.clear();
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Makes the row of an open entry of a type, in the scope whose
    /// environment is given. Only the writer makes an unknown, and each
    /// of its makers makes the row with it. The environment holds a value
    /// at each level the writer had a binder where it made the unknown:
    /// a solution is written over those binders and read in that
    /// environment, so the two are one scope. O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment holds more or fewer values than
    /// the unknown has binders around it.
    pub(crate) fn entry_made(
        &mut self,
        unknown: R::Unknown,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Result<(), Wrong> {
        if self.state.region.depth(environment) != Work::unknown_depth(&self.work, unknown) {
            return Err(Wrong::Malformed);
        }
        self.entries.make(unknown, Entry::Of { type_, environment });
        Ok(())
    }

    /// Makes the row of an entry that stands for the kind of a function
    /// type not found yet. O(1).
    pub(crate) fn kind_entry_made(&mut self, unknown: R::Unknown) {
        self.entries.make(unknown, Entry::Kind { last: false });
        self.made_as(unknown, MadeAs::Kind);
    }

    /// Tells the driver of an entry made, with where it stands and the
    /// refinement in force. O(1).
    pub(crate) fn made_as(&mut self, unknown: R::Unknown, as_: MadeAs<R::Unknown>) {
        let made = Made {
            unknown,
            as_,
            spot: self.standing,
            refined: self.refinement(),
        };
        self.entries.made.push(made);
    }

    /// The kind an entry stands for, and whether it is final: none while
    /// the classes it rests on wait on an open entry. O(1).
    pub(crate) fn kind_standing(&mut self, unknown: R::Unknown) -> Option<(Kind, bool)> {
        let Entry::Kind { last } = self.entries.row(unknown) else {
            return None;
        };
        let kind = self.work.kind_found(unknown)?;
        Some((kind, last))
    }

    /// Says the kind an entry stands for, the least so far or the last:
    /// what waits on it is told, as for an entry given a value
    /// (`take_given`), where it changed. A checkpoint given up writes
    /// back what it stood for. O(1).
    pub(crate) fn kind_stands(&mut self, unknown: R::Unknown, kind: Kind, last: bool) {
        let before = self.kind_standing(unknown);
        if before == Some((kind, last)) {
            return;
        }
        self.work.find_kind(unknown, Some(kind));
        if let Some(Entry::Kind { last: row }) = self.entries.rows.get_mut(unknown.number()) {
            *row = last;
        }
        if self.attempts > 0 {
            self.entries.kinds_found.push((unknown, before));
        }
        self.entries.told.push(unknown);
    }

    /// Keeps a question of a kind that waits on an open entry, for the
    /// driver to ask again once that one is given (`take_kinds_waiting`).
    pub(crate) fn kind_waits_on(
        &mut self,
        question: crate::rules::run::KindQuestion<R::Unknown>,
        on: R::Unknown,
    ) {
        let refined = self.refinement();
        self.entries.kinds_waiting.push(KindWaits {
            question,
            on,
            refined,
        });
    }

    /// Keeps a value a node states that waits on an open entry, with the
    /// entry written in its place, for the driver to compare once that
    /// one is given (`take_stated_waiting`).
    pub(crate) fn stated_waits_on(
        &mut self,
        entry: R::Unknown,
        written: Value<R::Unknown>,
        value: Value<R::Unknown>,
        on: R::Unknown,
    ) {
        let refined = self.refinement();
        self.entries.stated_waiting.push(StatedWaits {
            entry,
            written,
            value,
            on,
            refined,
        });
    }

    /// Keeps what the part of a statement reserved in front gave, beside
    /// the value of the entry that stands for the statement, which was
    /// given it at once (`settle_reserved`). O(the members).
    pub(crate) fn reserved_gave(
        &mut self,
        reserved: R::Unknown,
        verdict: Verdict,
        members: &[Leaned<R::Unknown>],
    ) {
        self.entries
            .verdicts
            .insert(reserved, (verdict, members.to_vec()));
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// a member is an action where `acts` holds at its number, as the end
    /// of the block found them (`leaned_decided`).
    pub fn leaned_decided_as(&self, leaned: Leaned<R::Unknown>, acts: &[bool]) -> bool {
        self.leaned_decided(leaned, |member| Some(acts[member.index()]))
            .unwrap_or(false)
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// each member is as `acts` says: none where something is not decided
    /// yet. A statement reserved in front is what its part gave, which may
    /// lean on others in turn: a walk of those, O(what it reaches).
    pub(crate) fn leaned_decided(
        &self,
        leaned: Leaned<R::Unknown>,
        acts: impl Fn(luminus_terms::Member) -> Option<bool>,
    ) -> Option<bool> {
        let mut open = false;
        let mut next = vec![leaned];
        while let Some(leaned) = next.pop() {
            match leaned {
                Leaned::Member(member) => match acts(member) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => open = true,
                },
                Leaned::Reserved(unknown) => match self.entries.verdicts.get(&unknown) {
                    Some((Verdict::NoTerm, _)) => return Some(true),
                    Some((Verdict::Term, _)) => {}
                    Some((Verdict::Undecided, members)) => next.extend_from_slice(members),
                    None => open = true,
                },
            }
        }
        (!open).then_some(false)
    }

    /// The entries the kernel made since this was last asked, in the
    /// order made, given up or not: whoever drives keeps what it knows of
    /// each by its number. O(1) beside the list.
    pub fn take_made(&mut self) -> Vec<Made<R::Unknown>> {
        std::mem::take(&mut self.entries.made)
    }

    /// The questions of a kind that wait, kept since this was last asked,
    /// in the order asked: whoever drives asks each again once what it
    /// waits on is given (`kind_asked`). An attempt given up takes back
    /// those it kept. O(1) beside the list.
    pub fn take_kinds_waiting(&mut self) -> Vec<KindWaits<R::Unknown>> {
        std::mem::take(&mut self.entries.kinds_waiting)
    }

    /// The values a node states that wait, kept since this was last
    /// asked, in the order kept: whoever drives compares each with the
    /// entry written in its place once what it waits on is given. An
    /// attempt given up takes back those it kept. O(1) beside the list.
    pub fn take_stated_waiting(&mut self) -> Vec<StatedWaits<R::Unknown>> {
        std::mem::take(&mut self.entries.stated_waiting)
    }

    /// The entries given a value since this was last asked, in the order
    /// given: what waits on each may go on. An attempt given up takes back
    /// those it gave. O(1) beside the list.
    pub fn take_given(&mut self) -> Vec<R::Unknown> {
        std::mem::take(&mut self.entries.told)
    }

    /// How many entries of a type are open: made, not given up, and given
    /// no value. O(1).
    pub fn entries_open(&self) -> usize {
        self.entries.open
    }

    /// Gives up an open entry that no term holds, a question asked of a
    /// hole made to be asked and then dropped: nothing may give it a
    /// value then, whatever comes of an attempt around, and a block may
    /// stand with it. O(1).
    ///
    /// # Errors
    ///
    /// `Given::NotOpen` where it is no open entry of a type, and
    /// `Given::Twice` where it has a value.
    pub fn give_up_entry(&mut self, unknown: R::Unknown) -> Result<(), Wrong> {
        let Entry::Of { .. } = self.entries.row(unknown) else {
            return Err(Wrong::Given(Given::NotOpen));
        };
        if self.work.solution(unknown).is_some() {
            return Err(Wrong::Given(Given::Twice));
        }
        self.entries.give_up(unknown);
        Ok(())
    }

    /// Whether an entry was given up: made in an attempt given up, or
    /// given up as no term holds it (`give_up_entry`). Nothing may give
    /// it a value, and no stage answers for it. O(1).
    pub fn entry_given_up(&self, unknown: R::Unknown) -> bool {
        matches!(self.entries.row(unknown), Entry::GivenUp)
    }

    /// The type of an open entry; none for one of a kind, or given up.
    /// O(1).
    pub fn entry_type(&self, unknown: R::Unknown) -> Option<Value<R::Unknown>> {
        self.entries.type_of(unknown)
    }

    /// The level of the binder of a local, where the local is in an
    /// environment: the value there at that level is the local. None for
    /// a local no writer bound. O(the frames inside the one that holds
    /// the level).
    pub(crate) fn level_in(
        &self,
        local: crate::rules::value::Local<R::Unknown>,
        environment: Environment,
    ) -> Option<u32> {
        let level = self.state.region.locals[local.0].level?;
        (self.state.region.at_level(environment, level) == Some(Value::Local(local)))
            .then_some(level)
    }

    /// The level of the binder of a local in scope: in the scope of an
    /// entry, or where the writer stands now. O(the frames walked).
    pub fn local_level(
        &mut self,
        local: crate::rules::value::Local<R::Unknown>,
        seen_from: Option<R::Unknown>,
    ) -> Option<u32> {
        let environment = match seen_from {
            None => self.work.environment_now(),
            Some(unknown) => self.entry_environment(unknown)?,
        };
        self.level_in(local, environment)
    }

    /// How many values the scope of an entry of a type holds; none for
    /// an entry of no type. O(1).
    pub fn scope_depth(&self, unknown: R::Unknown) -> Option<u32> {
        Some(self.state.region.depth(self.entry_environment(unknown)?))
    }

    /// The local at a level of the scope of an entry of a type, where the
    /// value there is one. O(the frames walked).
    pub fn scope_local(
        &self,
        unknown: R::Unknown,
        level: u32,
    ) -> Option<crate::rules::value::Local<R::Unknown>> {
        let environment = self.entry_environment(unknown)?;
        match self.state.region.at_level(environment, level)? {
            Value::Local(local) => Some(local),
            _ => None,
        }
    }

    /// Whether the scope of an entry is the scope now, or one it goes
    /// on from: the writer stands where every value of its environment
    /// is. False for an entry of no type. O(the frames walked).
    pub fn scope_open(&mut self, unknown: R::Unknown) -> bool {
        let now = self.work.environment_now();
        self.entry_environment(unknown)
            .is_some_and(|home| self.environment_within(home, now))
    }

    /// Whether the scope of `inner` is that of `outer` or goes on from
    /// it: the environment of `inner` holds the innermost value of that
    /// of `outer` at its level. False for an entry of no type. O(the
    /// frames walked).
    pub fn scope_within(&self, outer: R::Unknown, inner: R::Unknown) -> bool {
        let (Some(outer), Some(inner)) =
            (self.entry_environment(outer), self.entry_environment(inner))
        else {
            return false;
        };
        self.environment_within(outer, inner)
    }

    /// Whether `inner` holds every value of `outer`, which it holds where
    /// it holds the innermost at its level. O(the frames walked).
    pub(crate) fn environment_within(&self, outer: Environment, inner: Environment) -> bool {
        let region = &self.state.region;
        let Some(innermost) = region.depth(outer).checked_sub(1) else {
            return true;
        };
        let value = region.at_level(outer, innermost);
        value.is_some() && region.at_level(inner, innermost) == value
    }

    /// The environment of the scope of an open entry of a type. O(1).
    pub fn entry_environment(&self, unknown: R::Unknown) -> Option<Environment> {
        self.entries.environment(unknown)
    }

    /// Gives an open entry its value, a term of its scope: the one way an
    /// entry gets one but the raise, which makes its entry given
    /// (`give_part`). Where a rule showed the term's type, `showing`
    /// says what showed it, read in O(1). Where none did, the term is
    /// checked against the entry's type in the entry's scope by the
    /// kernel's driver, as a question asked for its answer alone, so what
    /// the check made and logged is taken back (`shown`) and whoever
    /// found the value is trusted for nothing; a check that waits on
    /// another open entry gives nothing, and the answer is what it waits
    /// on. A checkpoint given up takes the value back. O(1) past checking
    /// the term.
    ///
    /// # Errors
    ///
    /// `Given` where the entry is no open entry of a type, has a value
    /// already, or the value reads a binder opened after it was made;
    /// `Given::Type` where what showed the type showed another, or what
    /// checking the term against the entry's type refuses; the bound of
    /// the check; and the unknown the check waits on.
    pub fn give_entry(
        &mut self,
        unknown: R::Unknown,
        value: Term,
        showing: Showing<'_, R::Unknown>,
    ) -> Result<(), Refusal<R::Unknown>> {
        let (type_, environment) = self.open_entry(unknown, value)?;
        let shown = match showing.0 {
            Shows::Nothing => return self.checked_given(unknown, value, type_, environment),
            Shows::Part(part) => part.made.environment == environment && part.type_ == type_,
            Shows::Type(shown) => shown == type_,
        };
        if !shown {
            return Err(Wrong::Given(Given::Type).into());
        }
        self.filled(unknown, value);
        Ok(())
    }

    /// Gives an entry a term its check against the entry's type in the
    /// entry's environment shows of that type (`shown`).
    fn checked_given(
        &mut self,
        unknown: R::Unknown,
        value: Term,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Result<(), Refusal<R::Unknown>> {
        self.shown(value, environment, type_)?;
        self.filled(unknown, value);
        Ok(())
    }

    /// Whether a term is of a type in an environment, by the kernel's
    /// driver, asked aside: everything the check made and logged is taken
    /// back, and the writer stands where it stood. O(the term).
    ///
    /// # Errors
    ///
    /// `Given::Type` where the term is of another type, what else checking
    /// it refuses, the bound of the check, and the unknown the check waits
    /// on, which is no value of the region and so leaves the check.
    fn shown(
        &mut self,
        value: Term,
        environment: Environment,
        type_: Value<R::Unknown>,
    ) -> Result<(), Refusal<R::Unknown>> {
        let trial = self.tentative();
        // A value given is checked here, and a comparison that waits says
        // what it waits on: none is handed back.
        let reading = std::mem::replace(&mut self.reading_back, false);
        let read = self.read_at(value, environment, Some(type_));
        self.reading_back = reading;
        self.give_up_tentative(trial);
        match read.map_err(Refusal::bare) {
            Ok(_) => Ok(()),
            Err(refusal) if refusal.is_mismatch() => Err(Wrong::Given(Given::Type).into()),
            Err(refusal) => Err(refusal),
        }
    }

    /// The type and the environment of an open entry that `value` may
    /// be given to: one of a type, with no value yet, whose scope the
    /// value reads within. O(1).
    fn open_entry(
        &mut self,
        unknown: R::Unknown,
        value: Term,
    ) -> Result<(Value<R::Unknown>, Environment), Wrong> {
        let Entry::Of { type_, environment } = self.entries.row(unknown) else {
            return Err(Wrong::Given(Given::NotOpen));
        };
        if self.work.solution(unknown).is_some() {
            return Err(Wrong::Given(Given::Twice));
        }
        let depth = self.work.unknown_depth(unknown);
        if self.work.free_range(value) > depth {
            return Err(Wrong::Given(Given::OutOfScope));
        }
        Ok((type_, environment))
    }

    /// Writes the value of an entry and notes it given, for a checkpoint
    /// to take back: the one writer of a value, behind `give_entry` and
    /// `give_part`. O(1).
    fn filled(&mut self, unknown: R::Unknown, value: Term) {
        self.work.fill(unknown, value);
        self.entries.note_given(unknown, self.attempts);
    }

    /// Reads a term written back by the kernel's driver, where nothing is
    /// counted: inferred, or checked against `expected`. A function in it
    /// is no body in work: the function a join point or a member awaits
    /// as its body is held back while it is read (`termination.rs`,
    /// `hold_body`), so its binders are no parameters the calls of that
    /// body are read against. It is no position of the program: a call
    /// there of a member not decided yet leans on nothing
    /// (`Count::read_back`). The term stands in the block where it is
    /// written, so it is taken where it is read: nothing of it is
    /// counted, and what its walk owes is judged there. O(the term).
    pub(crate) fn read_at(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value<R::Unknown>>,
    ) -> Result<crate::rules::typed::Typed<R::Unknown>, Refusal<R::Unknown>> {
        let held = self.hold_body();
        self.enter_erased();
        self.count.read_back += 1;
        let typed = match expected {
            Some(expected) => self.check(term, environment, expected),
            None => self.infer(term, environment),
        };
        if let Ok(typed) = &typed {
            self.stands_inside(typed);
        }
        self.count.read_back -= 1;
        self.leave();
        self.body_awaited_again(held);
        typed
    }

    /// Gives an entry the writer made to stand for a term under fewer
    /// binders (`Work::raise`) that term: its row is the term's type
    /// in the term's environment, and what typed the term there shows it
    /// (a part, a statement a rule wrote), so the term is not read again.
    /// It is new, so it is open, and the raise made it at the term's own
    /// depth. O(1).
    pub(crate) fn give_part(
        &mut self,
        unknown: R::Unknown,
        term: Term,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) {
        // Given at once, so no solution is ever written over its depth:
        // its row is the part's, and `entry_made`'s check is for an entry
        // that stays open.
        self.entries.make(unknown, Entry::Of { type_, environment });
        self.filled(unknown, term);
    }
}
