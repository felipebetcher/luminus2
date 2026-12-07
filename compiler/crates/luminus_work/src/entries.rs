//! The open entries of the block in work (`typing/entries.rs` makes and
//! gives them): a row for each unknown at its index, with its type and
//! the environment of its scope, or that it stands for a kind, or that it
//! was made in an attempt given up.
//!
//! Time: O(1) to make, read or give an entry; a rollback O(the entries
//! made or given since its mark). Space: one row for each unknown.

use crate::builder::Writer;
use crate::value::Environment;
use crate::value::Refinement;
use crate::value::Value;
use luminus_structures::Set;
use luminus_terms::Kind;
use luminus_terms::Member;
use luminus_terms::Unknown;

/// A row of the table.
#[derive(Clone, Copy, Debug)]
pub enum Entry {
    /// An entry of a type, of the scope whose environment this is,
    /// under the refinement in force where it was made: what fills it
    /// holds there, so it is checked under that refinement alone.
    Of {
        type_: Value,
        environment: Environment,
        refined: Option<Refinement>,
    },
    /// The kind of a function type not found yet (`log.rs`, `kind_of`):
    /// the kind found so far is the builder's (`Work::kind_found`),
    /// and `last` says it is final, not the least so far of a function
    /// type that reads a `type` of the block that lacks constructors.
    Kind { last: bool },
    /// Made in an attempt given up: its type was a value of the attempt,
    /// released with it.
    GivenUp,
}

/// What indexes the table: an unknown of the writer.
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

/// An entry the rules made, told to the driver (`Check::take_made`):
/// how, where the driver stood (`Check::at`), and the refinement in
/// force there.
#[derive(Clone, Copy, Debug)]
pub struct Made {
    pub unknown: Unknown,
    pub as_: MadeAs,
    pub spot: crate::run::Spot,
    pub refined: Option<crate::value::Refinement>,
}

/// Why the rules made an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MadeAs {
    /// In the scope now, for a node a rule writes: what the end of its
    /// statement must see given.
    Here,
    /// In the scope of another entry, `scope`, to stand for one of a
    /// deeper scope, `stands_for`, which is solved to it (quote's
    /// restriction).
    Beside { scope: Unknown, stands_for: Unknown },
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
    pub question: crate::run::KindQuestion,
    pub on: Unknown,
}

/// The open entries of the block in work, and those given a value since
/// the outermost checkpoint open.
pub struct Entries {
    pub rows: Vec<Entry>,
    /// How many rows are of a type and given no value.
    pub open: usize,
    /// How many rows stand for a kind not found yet.
    pub kinds_open: usize,
    /// The entries given a value while a checkpoint is open, in the
    /// order given: giving it up takes each value back.
    given: Vec<Unknown>,
    /// The entries given a value since the driver last took them, in the
    /// order given (`Check::take_given`): what waits on each wakes.
    pub told: Vec<Unknown>,
    /// The kinds found while a checkpoint is open, each with what it
    /// stood for before: giving it up writes each back.
    pub kinds_found: Vec<(Unknown, Option<(Kind, bool)>)>,
    /// The questions of a kind that wait on an open entry since the
    /// driver last took them, in the order asked (`Check::take_kinds_waiting`).
    pub kinds_waiting: Vec<KindWaits>,
    /// What the part of each statement reserved in front gave, by the
    /// entry that stands for the statement's value, given with that value
    /// (`settle_reserved`) and taken back with it.
    // tidy(table): no answer: what the part of each statement reserved in front gave, given with
    // that statement's value and taken back with it
    pub verdicts: luminus_structures::Map<Unknown, (Verdict, Vec<Leaned>)>,
    /// The entries made since the driver last took them, in the order
    /// made (`Check::take_made`). No checkpoint takes one back: an entry
    /// an attempt gave up keeps its number.
    pub made: Vec<Made>,
    /// How many marks are open on the entries (`Block`): what is given
    /// while one is is kept to take back, and forgotten once none is.
    marks: u32,
}

impl Default for Entries {
    fn default() -> Self {
        Self::new()
    }
}

impl Entries {
    pub(crate) fn new() -> Self {
        Self {
            rows: Vec::new(),
            open: 0,
            kinds_open: 0,
            given: Vec::new(),
            told: Vec::new(),
            kinds_found: Vec::new(),
            kinds_waiting: Vec::new(),
            verdicts: luminus_structures::Map::new(),
            made: Vec::new(),
            marks: 0,
        }
    }

    /// Makes the row of an entry. A number the writer gave no row is
    /// none: no open entry. O(1), amortized.
    pub fn make(&mut self, unknown: Unknown, entry: Entry) {
        let at = unknown.number();
        if self.rows.len() <= at {
            self.rows.resize(at + 1, Entry::GivenUp);
        }
        match entry {
            Entry::Of { .. } => self.open += 1,
            Entry::Kind { .. } => self.kinds_open += 1,
            Entry::GivenUp => {}
        }
        self.rows[at] = entry;
    }

    /// How many rows the table holds: one past the last entry made.
    pub fn made(&self) -> usize {
        self.rows.len()
    }

    /// The row of an entry; given up where the table made none. O(1).
    pub fn row(&self, unknown: Unknown) -> Entry {
        self.rows
            .get(unknown.number())
            .copied()
            .unwrap_or(Entry::GivenUp)
    }

    /// The type of an entry of a type. O(1).
    pub fn type_of(&self, unknown: Unknown) -> Option<Value> {
        match self.row(unknown) {
            Entry::Of { type_, .. } => Some(type_),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// The environment of the scope of an entry of a type. O(1).
    pub fn environment(&self, unknown: Unknown) -> Option<Environment> {
        match self.row(unknown) {
            Entry::Of { environment, .. } => Some(environment),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// The refinement an entry of a type was made under. O(1).
    pub fn refinement(&self, unknown: Unknown) -> Option<Option<Refinement>> {
        match self.row(unknown) {
            Entry::Of { refined, .. } => Some(refined),
            Entry::Kind { .. } | Entry::GivenUp => None,
        }
    }

    /// Gives up an open entry: nothing will give it a value. O(1).
    pub fn give_up(&mut self, unknown: Unknown) {
        self.open -= 1;
        self.rows[unknown.number()] = Entry::GivenUp;
    }

    /// Notes an entry given a value, for a checkpoint open to take back
    /// and for the driver to take.
    pub fn note_given(&mut self, unknown: Unknown) {
        self.open -= 1;
        if self.marks > 0 {
            self.given.push(unknown);
        }
        self.told.push(unknown);
    }

    /// Marks the entries. Every field is named, so one added does not
    /// build until it says how it comes back. O(1).
    pub(crate) fn mark(&mut self) -> EntriesMark {
        let Self {
            rows,
            // Counts the rows keep, which `back` counts again from them.
            open: _,
            kinds_open: _,
            given,
            told,
            kinds_found,
            kinds_waiting,
            // Given with an entry's value and taken back with it (`back`).
            verdicts: _,
            // No checkpoint takes an entry made back: it keeps its number.
            made: _,
            marks,
        } = self;
        *marks += 1;
        EntriesMark {
            rows: rows.len(),
            given: given.len(),
            told: told.len(),
            kinds_found: kinds_found.len(),
            kinds_waiting: kinds_waiting.len(),
        }
    }

    /// Gives back, newest first, the entries given since a mark, whose
    /// values `take_back` takes, and gives up the rows made since: one
    /// made and given since is open no more either way. What the driver
    /// was not told of them it is never told; what it took inside the
    /// attempt it takes back itself.
    pub(crate) fn back<'s>(&mut self, mark: EntriesMark, work: &mut Writer<'s>) {
        self.marks -= 1;
        self.told.truncate(mark.told);
        self.kinds_waiting.truncate(mark.kinds_waiting);
        for (unknown, before) in self.kinds_found.drain(mark.kinds_found..).rev() {
            if before.is_none()
                && matches!(self.rows.get(unknown.number()), Some(Entry::Kind { .. }))
            {
                self.kinds_open += 1;
            }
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
        // A kind made since was found, if at all, since: it is open.
        for row in &mut self.rows[made..] {
            match row {
                Entry::Of { .. } => self.open -= 1,
                Entry::Kind { .. } => self.kinds_open -= 1,
                Entry::GivenUp => {}
            }
            *row = Entry::GivenUp;
        }
        self.settled();
    }

    /// Keeps what was given since a mark.
    pub(crate) fn keep(&mut self, _: EntriesMark) {
        self.marks -= 1;
        self.settled();
    }

    /// Forgets the entries given once no mark is open: no attempt can
    /// take them back.
    fn settled(&mut self) {
        if self.marks == 0 {
            self.given.clear();
            self.kinds_found.clear();
        }
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// each member is as `acts` says: none where something is not decided
    /// yet. A statement reserved in front is what its part gave, which may
    /// lean on others in turn, the same one by several ways, and on itself
    /// through a function its part holds: each is read once. A value runs
    /// a call that is no term at a depth where a chain of these ends in one
    /// (`language/syntax.md`, Blocks), so a statement met again adds
    /// nothing. O(the statements and members it reaches).
    // tidy(ends): the statements a verdict leaned on, each read once (`met`)
    pub fn leaned_decided(
        &self,
        leaned: Leaned,
        acts: impl Fn(Member) -> Option<bool>,
    ) -> Option<bool> {
        let mut open = false;
        let mut next = vec![leaned];
        let mut met: Set<Unknown> = Set::default();
        while let Some(leaned) = next.pop() {
            match leaned {
                Leaned::Member(member) => match acts(member) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => open = true,
                },
                Leaned::Reserved(unknown) => {
                    if !met.insert(unknown) {
                        continue;
                    }
                    match self.verdicts.get(&unknown) {
                        Some((Verdict::NoTerm, _)) => return Some(true),
                        Some((Verdict::Term, _)) => {}
                        Some((Verdict::Undecided, members)) => next.extend_from_slice(members),
                        None => open = true,
                    }
                }
            }
        }
        (!open).then_some(false)
    }
}

/// Where the table stood at a checkpoint, moved into the one `back`
/// that comes back to it.
#[derive(Debug)]
#[must_use]
pub(crate) struct EntriesMark {
    rows: usize,
    given: usize,
    told: usize,
    kinds_found: usize,
    kinds_waiting: usize,
}

/// What the rule of a call answers of the call.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Verdict {
    /// It is a function of its arguments.
    Term,
    /// It is a term where the members it leans on are no actions.
    Undecided,
    /// It gives a new value.
    NoTerm,
}

/// What a verdict not decided yet leans on: a member of the block in
/// work whose answer is not known yet, or a statement reserved in front
/// whose part is not walked yet (`Check::reserve`), which gives a new
/// value or a term once it is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaned {
    Member(Member),
    Reserved(Unknown),
}
