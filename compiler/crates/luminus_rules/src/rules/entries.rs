//! The open entries of the block in work (`compiler/architecture.md`,
//! Unknowns): an unknown is an entry of the context that may be given a
//! value once.
//!
//! The table is the rules', one row at the index of each unknown the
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
//! a type (`ng_kernel/nCic.ml`), given to the rules as data, which never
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
//! conversion met and quote wrote, the driver of a finished term checks it against
//! the entry's type in the entry's scope, asked aside; a check that waits
//! on another open entry gives nothing and says what it waits on, so no
//! value stands whose type no rule showed. The raise makes its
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

use luminus_terms::Unknown;
use luminus_terms::{BinderLevel, Depth, Kind, Read as _, Term};

use crate::rules::action::{Leaned, Verdict};
use crate::rules::check::Check;
use crate::rules::run::{Given, Refusal, Wrong};
use crate::rules::value::{Environment, Refinement, Value};
use crate::writer::builder::Writer;

/// What indexes the table: an unknown of the writer.
pub trait Numbered: Copy {
    /// Its place among the unknowns of the block in work.
    fn number(self) -> usize;
}

/// How a term written back is read (`Check::read_at`).
pub(crate) enum ReadAs {
    /// Its type found.
    Inferred,
    /// Checked against a type.
    Checked(Value),
    /// Found, as the declared type of the member in work.
    Signature(crate::rules::termination::AwaitedSignature),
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
pub(crate) enum Entry {
    /// An entry of a type, of the scope whose environment this is,
    /// under the refinement in force where it was made: what fills it
    /// holds there, so it is checked under that refinement alone.
    Of {
        type_: Value,
        environment: Environment,
        refined: Option<Refinement>,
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
/// a rule makes; only the rules say a type a rule gave the term.
#[derive(Clone, Copy)]
pub struct Showing<'a>(Shows<'a>);

#[derive(Clone, Copy)]
enum Shows<'a> {
    /// Nothing: the driver of a finished term checks the term.
    Nothing,
    /// A part a rule typed, at the entry's type in the entry's scope.
    Part(&'a crate::rules::typed::Typed),
    /// The type a rule gave the term, which the entry was made at: the
    /// binding of a statement, or another entry made at that type.
    Type(Value),
}

impl<'a> Showing<'a> {
    /// Nothing shows the type: the term is checked.
    #[must_use]
    pub fn nothing() -> Self {
        Self(Shows::Nothing)
    }

    /// A part a rule typed at the entry's type, in the entry's scope.
    #[must_use]
    pub(crate) fn part(part: &'a crate::rules::typed::Typed) -> Self {
        Self(Shows::Part(part))
    }

    /// The type a rule gave the term.
    pub(crate) fn of_type(type_: Value) -> Self {
        Self(Shows::Type(type_))
    }
}

/// The open entries of the block in work, and those given a value since
/// the outermost checkpoint open.
pub(crate) struct Entries {
    rows: Vec<Entry>,
    /// How many rows are of a type and given no value.
    open: usize,
    /// The entries given a value while a checkpoint is open, in the
    /// order given: giving it up takes each value back.
    given: Vec<Unknown>,
    /// The entries given a value since the driver last took them, in the
    /// order given (`Check::take_given`): what waits on each wakes.
    told: Vec<Unknown>,
    /// The kinds found while a checkpoint is open, each with what it
    /// stood for before: giving it up writes each back.
    kinds_found: Vec<(Unknown, Option<(Kind, bool)>)>,
    /// The questions of a kind that wait on an open entry since the
    /// driver last took them, in the order asked (`Check::take_kinds_waiting`).
    kinds_waiting: Vec<KindWaits>,
    /// The values a node states that could not be written yet, each with
    /// the entry written in its place, since the driver last took them,
    /// in the order kept (`Check::take_stated_waiting`).
    stated_waiting: Vec<StatedWaits>,
    /// What the part of each statement reserved in front gave, by the
    /// entry that stands for the statement's value, given with that value
    /// (`settle_reserved`) and taken back with it.
    verdicts: luminus_structures::Map<Unknown, (Verdict, Vec<Leaned>)>,
    /// The entries made since the driver last took them, in the order
    /// made (`Check::take_made`). No checkpoint takes one back: an entry
    /// an attempt gave up keeps its number.
    made: Vec<Made>,
}

/// An entry the rules made, told to the driver (`Check::take_made`):
/// how, where the driver stood (`Check::at`), and the refinement in
/// force there.
#[derive(Clone, Copy, Debug)]
pub struct Made {
    pub unknown: Unknown,
    pub as_: MadeAs,
    pub spot: crate::rules::count::Spot,
    pub refined: Option<crate::rules::value::Refinement>,
}

/// Why the rules made an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MadeAs {
    /// In the scope now, for a node a rule writes: what the end of its
    /// statement must see given.
    Here,
    /// In the scope of another entry, at the type of one of a deeper
    /// scope (quote's restriction).
    Beside(Unknown),
    /// To stand for a part written under fewer binders, given its value
    /// at once (the raise).
    Raised,
    /// For the kind of a function type not found yet.
    Kind,
}

/// A question of the kind of a function type that waits on an open
/// entry: asked again once that one is given its value
/// (`Check::kind_asked`), under the refinement it was asked under, which
/// the question holds.
#[derive(Clone, Debug)]
pub struct KindWaits {
    pub question: crate::rules::run::KindQuestion,
    pub on: Unknown,
}

/// A value a node states that could not be written yet, which waits on
/// an open entry: the entry written in its place is to be the value,
/// compared by the driver once that one is given its value
/// (`Check::stated_value`), as a comparison kept is, under the
/// refinement it was kept under (`Check::where_asked`).
#[derive(Clone, Copy, Debug)]
pub struct StatedWaits {
    /// The entry written in the value's place.
    pub entry: Unknown,
    /// The value of the entry where it was written, found, against the
    /// value the node states, expected.
    pub comparison: crate::rules::undecided::Comparison,
    pub on: Unknown,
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

impl Entries {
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
    pub(crate) fn make(&mut self, unknown: Unknown, entry: Entry) {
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
    pub(crate) fn row(&self, unknown: Unknown) -> Entry {
        self.rows
            .get(unknown.number())
            .copied()
            .unwrap_or(Entry::GivenUp)
    }

    /// The type of an entry of a type. O(1).
    pub(crate) fn type_of(&self, unknown: Unknown) -> Option<Value> {
        match self.row(unknown) {
            Entry::Of { type_, .. } => Some(type_),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// The environment of the scope of an entry of a type. O(1).
    pub(crate) fn environment(&self, unknown: Unknown) -> Option<Environment> {
        match self.row(unknown) {
            Entry::Of { environment, .. } => Some(environment),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// The refinement an entry of a type was made under. O(1).
    pub(crate) fn refinement(&self, unknown: Unknown) -> Option<Option<Refinement>> {
        match self.row(unknown) {
            Entry::Of { refined, .. } => Some(refined),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// Gives up an open entry: nothing will give it a value. O(1).
    pub(crate) fn give_up(&mut self, unknown: Unknown) {
        self.open -= 1;
        self.rows[unknown.number()] = Entry::GivenUp;
    }

    /// Notes an entry given a value, for a checkpoint open to take back
    /// and for the driver to take.
    pub(crate) fn note_given(&mut self, unknown: Unknown, attempts: u32) {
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
    pub(crate) fn back<'s>(&mut self, mark: EntriesMark, work: &mut Writer<'s>) {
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

impl<'s> Check<'s> {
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
        unknown: Unknown,
        type_: Value,
        (environment, refined): (Environment, Option<Refinement>),
    ) -> Result<(), Wrong> {
        if self.state.region().depth(environment) != self.work.unknown_depth(unknown) {
            return Err(Wrong::Malformed);
        }
        self.entries.make(
            unknown,
            Entry::Of {
                type_,
                environment,
                refined,
            },
        );
        Ok(())
    }

    /// Makes the row of an entry that stands for the kind of a function
    /// type not found yet. O(1).
    pub(crate) fn kind_entry_made(&mut self, unknown: Unknown) {
        self.entries.make(unknown, Entry::Kind { last: false });
        self.made_as(unknown, MadeAs::Kind);
    }

    /// Tells the driver of an entry made, with where it stands and the
    /// refinement in force. O(1).
    pub(crate) fn made_as(&mut self, unknown: Unknown, as_: MadeAs) {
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
    pub(crate) fn kind_standing(&mut self, unknown: Unknown) -> Option<(Kind, bool)> {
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
    pub(crate) fn kind_stands(&mut self, unknown: Unknown, kind: Kind, last: bool) {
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
    pub(crate) fn kind_waits_on(&mut self, question: crate::rules::run::KindQuestion, on: Unknown) {
        self.entries.kinds_waiting.push(KindWaits { question, on });
    }

    /// Keeps a value a node states that waits on an open entry, with the
    /// entry written in its place, for the driver to compare once that
    /// one is given (`take_stated_waiting`).
    pub(crate) fn stated_waits_on(
        &mut self,
        entry: Unknown,
        written: Value,
        value: Value,
        on: Unknown,
    ) {
        let comparison = crate::rules::undecided::Comparison::new(self, written, value);
        self.entries.stated_waiting.push(StatedWaits {
            entry,
            comparison,
            on,
        });
    }

    /// Keeps what the part of a statement reserved in front gave, beside
    /// the value of the entry that stands for the statement, which was
    /// given it at once (`settle_reserved`). O(the members).
    pub(crate) fn reserved_gave(
        &mut self,
        reserved: Unknown,
        verdict: Verdict,
        members: &[Leaned],
    ) {
        self.entries
            .verdicts
            .insert(reserved, (verdict, members.to_vec()));
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// a member is an action where `acts` holds at its number, as the end
    /// of the block found them (`leaned_decided`).
    pub fn leaned_decided_as(&self, leaned: Leaned, acts: &[bool]) -> bool {
        self.leaned_decided(leaned, |member| Some(acts[member.index()]))
            .unwrap_or(false)
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// each member is as `acts` says: none where something is not decided
    /// yet. A statement reserved in front is what its part gave, which may
    /// lean on others in turn: a walk of those, O(what it reaches).
    pub(crate) fn leaned_decided(
        &self,
        leaned: Leaned,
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

    /// The entries the rules made since this was last asked, in the
    /// order made, given up or not: whoever drives keeps what it knows of
    /// each by its number. O(1) beside the list.
    pub fn take_made(&mut self) -> Vec<Made> {
        std::mem::take(&mut self.entries.made)
    }

    /// The questions of a kind that wait, kept since this was last asked,
    /// in the order asked: whoever drives asks each again once what it
    /// waits on is given (`kind_asked`). An attempt given up takes back
    /// those it kept. O(1) beside the list.
    pub fn take_kinds_waiting(&mut self) -> Vec<KindWaits> {
        std::mem::take(&mut self.entries.kinds_waiting)
    }

    /// The values a node states that wait, kept since this was last
    /// asked, in the order kept: whoever drives compares each with the
    /// entry written in its place once what it waits on is given. An
    /// attempt given up takes back those it kept. O(1) beside the list.
    pub fn take_stated_waiting(&mut self) -> Vec<StatedWaits> {
        std::mem::take(&mut self.entries.stated_waiting)
    }

    /// The entries given a value since this was last asked, in the order
    /// given: what waits on each may go on. An attempt given up takes back
    /// those it gave. O(1) beside the list.
    pub fn take_given(&mut self) -> Vec<Unknown> {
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
    pub fn give_up_entry(&mut self, unknown: Unknown) -> Result<(), Wrong> {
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
    pub fn entry_given_up(&self, unknown: Unknown) -> bool {
        matches!(self.entries.row(unknown), Entry::GivenUp)
    }

    /// The type of an open entry; none for one of a kind, or given up.
    /// O(1).
    pub fn entry_type(&self, unknown: Unknown) -> Option<Value> {
        self.entries.type_of(unknown)
    }

    /// The level of the binder of a local, where the local is in an
    /// environment: the value there at that level is the local. None for
    /// a local no writer bound. O(the frames inside the one that holds
    /// the level).
    pub(crate) fn level_in(
        &self,
        local: crate::rules::value::Local,
        environment: Environment,
    ) -> Option<BinderLevel> {
        let level = self.state.region()[local].level()?;
        (self.state.region().at_level(environment, level) == Some(Value::Local(local)))
            .then_some(level)
    }

    /// The level of the binder of a local in scope: in the scope of an
    /// entry, or where the writer stands now. O(the frames walked).
    pub fn local_level(
        &mut self,
        local: crate::rules::value::Local,
        seen_from: Option<Unknown>,
    ) -> Option<BinderLevel> {
        let environment = match seen_from {
            None => self.work.environment_now(),
            Some(unknown) => self.entry_environment(unknown)?,
        };
        self.level_in(local, environment)
    }

    /// How many values the scope of an entry of a type holds; none for
    /// an entry of no type. O(1).
    pub fn scope_depth(&self, unknown: Unknown) -> Option<Depth> {
        Some(self.state.region().depth(self.entry_environment(unknown)?))
    }

    /// The local at a level of the scope of an entry of a type, where the
    /// value there is one. O(the frames walked).
    pub fn scope_local(
        &self,
        unknown: Unknown,
        level: BinderLevel,
    ) -> Option<crate::rules::value::Local> {
        let environment = self.entry_environment(unknown)?;
        match self.state.region().at_level(environment, level)? {
            Value::Local(local) => Some(local),
            _ => None,
        }
    }

    /// Whether the scope of an entry is the scope now, or one it goes
    /// on from: the writer stands where every value of its environment
    /// is. False for an entry of no type. O(the frames walked).
    pub(crate) fn scope_open(&mut self, unknown: Unknown) -> bool {
        let now = self.work.environment_now();
        self.entry_environment(unknown)
            .is_some_and(|home| self.environment_within(home, now))
    }

    /// Whether the scope of `inner` is that of `outer` or goes on from
    /// it: the environment of `inner` holds the innermost value of that
    /// of `outer` at its level. False for an entry of no type. O(the
    /// frames walked).
    pub fn scope_within(&self, outer: Unknown, inner: Unknown) -> bool {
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
        let region = &self.state.region();
        let Some(innermost) = region.depth(outer).innermost() else {
            return true;
        };
        let value = region.at_level(outer, innermost);
        value.is_some() && region.at_level(inner, innermost) == value
    }

    /// The environment of the scope of an open entry of a type. O(1).
    pub fn entry_environment(&self, unknown: Unknown) -> Option<Environment> {
        self.entries.environment(unknown)
    }

    /// Gives an open entry its value, a term of its scope: the one way an
    /// entry gets one but the raise, which makes its entry given
    /// (`give_part`). Where a rule showed the term's type, `showing`
    /// says what showed it, read in O(1). Where none did, the term is
    /// checked against the entry's type in the entry's scope by the
    /// driver of a finished term, as a question asked for its answer alone, so what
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
        unknown: Unknown,
        value: Term,
        showing: Showing<'_>,
    ) -> Result<(), Refusal> {
        let (type_, environment, refined) = self.open_entry(unknown, value)?;
        let shown = match showing.0 {
            Shows::Nothing => {
                return self.refined_as(refined, |check| {
                    check.checked_given(unknown, value, type_, environment)
                });
            }
            // A part made under a refinement the entry was not made under
            // may be of its type only where that refinement holds.
            Shows::Part(part) => {
                part.made.environment == environment
                    && part.type_ == type_
                    && self.state.region().encloses(part.made.refined, refined)
            }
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
        unknown: Unknown,
        value: Term,
        type_: Value,
        environment: Environment,
    ) -> Result<(), Refusal> {
        self.shown(value, environment, type_)?;
        self.filled(unknown, value);
        Ok(())
    }

    /// Whether a term is of a type in an environment, by the driver
    /// of a finished term, asked aside: everything the check made and logged is taken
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
        type_: Value,
    ) -> Result<(), Refusal> {
        let trial = self.checkpoint();
        // A value given is checked here, and a comparison that waits says
        // what it waits on: none is handed back.
        let reading = std::mem::replace(&mut self.reading_back, false);
        let read = self.read_at(value, environment, ReadAs::Checked(type_));
        self.reading_back = reading;
        // A term that stands is a term of the block: the facts about
        // levels its reading asked are the block's.
        match read {
            Ok(_) => self.rollback_keeping_levels(trial),
            Err(_) => self.rollback(trial),
        }
        match read.map_err(Refusal::bare) {
            Ok(_) => Ok(()),
            Err(refusal) if refusal.is_mismatch() => Err(Wrong::Given(Given::Type).into()),
            Err(refusal) => Err(refusal),
        }
    }

    /// The type, the environment and the refinement of an open entry
    /// that `value` may be given to: one of a type, with no value yet, whose scope the
    /// value reads within. O(1).
    fn open_entry(
        &mut self,
        unknown: Unknown,
        value: Term,
    ) -> Result<(Value, Environment, Option<Refinement>), Wrong> {
        let Entry::Of {
            type_,
            environment,
            refined,
        } = self.entries.row(unknown)
        else {
            return Err(Wrong::Given(Given::NotOpen));
        };
        if self.work.solution(unknown).is_some() {
            return Err(Wrong::Given(Given::Twice));
        }
        let depth = self.work.unknown_depth(unknown);
        if !depth.encloses(self.work.free_range(value)) {
            return Err(Wrong::Given(Given::OutOfScope));
        }
        Ok((type_, environment, refined))
    }

    /// Writes the value of an entry and notes it given, for a checkpoint
    /// to take back: the one writer of a value, behind `give_entry` and
    /// `give_part`. O(1).
    fn filled(&mut self, unknown: Unknown, value: Term) {
        self.work.fill(unknown, value);
        self.entries.note_given(unknown, self.attempts);
    }

    /// Reads a term written back by the driver of a finished term, where nothing is
    /// counted, as `read` says. A function in it is no body in work, since
    /// no rule of it is given the body awaited (`termination.rs`,
    /// `AwaitedBody`), and a function type in it is no signature unless
    /// it is the term, read as one. It is no position of the
    /// program: a call there of a member not decided yet leans on nothing
    /// (`Count::read_back`). The term stands in the block where it is
    /// written, so it is taken where it is read: nothing of it is
    /// counted, and what its walk owes is judged there. O(the term).
    pub(crate) fn read_at(
        &mut self,
        term: Term,
        environment: Environment,
        read: ReadAs,
    ) -> Result<crate::rules::typed::Typed, Refusal> {
        self.enter_erased();
        self.count.read_back += 1;
        let typed = match read {
            ReadAs::Checked(expected) => self.check(term, environment, expected),
            ReadAs::Inferred => self.infer(term, environment),
            ReadAs::Signature(signature) => self.infer_signature(term, environment, signature),
        };
        if let Ok(typed) = &typed {
            self.stands_inside(typed);
        }
        self.count.read_back -= 1;
        self.leave();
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
        unknown: Unknown,
        term: Term,
        type_: Value,
        environment: Environment,
    ) {
        // Given at once, so no solution is ever written over its depth:
        // its row is the part's, and `entry_made`'s check is for an entry
        // that stays open.
        let refined = self.refinement();
        self.entries.make(
            unknown,
            Entry::Of {
                type_,
                environment,
                refined,
            },
        );
        self.filled(unknown, term);
    }
}
