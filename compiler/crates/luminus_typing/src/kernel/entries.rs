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
//! table by index (`src/CheckerState/Meta.hs`). Gundry, McBride and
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
//! value stands whose type no rule showed. What its rules ask of classes,
//! as the class of a type given for a `proposition Type` binder, is
//! judged before the check is taken back; what of it waits on an unknown
//! is asked again where the block ends (`owed.rs`, `recheck_at_end`). The raise makes its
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
//! A value given with nothing to show its type was read by no rule where
//! its entry stands. Where the entry was made under a lambda, outside a
//! type, the count kept where it stood (`entry_made_here`), and the value
//! is read there once given, aside, keeping only what it captures
//! (`read_where_it_stood`): a mention "in what the checker solved there"
//! is a capture (`language/syntax.md`, What no lambda captures). Each
//! such value is read whole, when it is given, and none is given later:
//!
//! - The reading cannot wait. The value was read just before, aside, in
//!   the same environment and under the same refinement (`shown`), where a
//!   wait gives nothing; the reading where the hole stood differs only in
//!   where the count stands, which stops no rule, since the walk reads a
//!   position with what is known (`luminus_count`, `here.rs`). A reading
//!   that waits all the same is the compiler's fault, and no capture is
//!   taken for granted.
//! - An entry made in a definition is given before the definition ends,
//!   where the count clears where it stood (`settle`): an entry still open
//!   there is "cannot infer" (`luminus_checker`, `ends.rs`, `finished`),
//!   but a value decided late and what a place leaves, which are given
//!   with what shows their type and were walked where they stand, and so
//!   are not read here.
//!
//! Time: O(1) to make, read or give up a row, and to give a value whose
//! type was shown; a value checked costs the check of the term, and that
//! of a value given to an entry made under a lambda once more; a
//! checkpoint given up costs the rows made and the values given since.
//! Whether a local is in a scope costs the frames inside the one that
//! holds its level: the binding forms nested between the two.
//! Space: two words and a tag a row.

use luminus_count::for_rules::CountingForRules;
use luminus_terms::Unknown;
use luminus_terms::{BinderLevel, Depth, Inferable, Read as _, Term};
use luminus_work::for_rules::WorkForRules;

use crate::kernel::layer::Typing;
use crate::value::{Environment, Refinement, Value};
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::layer::Aside;
use luminus_work::entries::Entry;
use luminus_work::entries::KindWaits;
use luminus_work::entries::Leaned;
use luminus_work::entries::Made;
use luminus_work::entries::Verdict;
use luminus_work::run::{Given, Refusal, Wrong};

/// How a term written back is read (`Check::read_at`).
pub enum ReadAs {
    /// Its type found.
    Inferred,
    /// Checked against a type.
    Checked(Value),
    /// Read as an operand of this type is (`operand_read`): its type
    /// found where its term infers, checked against the type otherwise.
    Operand(Value),
    /// Found, as the declared type of the member in work.
    Signature(crate::kernel::termination::bodies::AwaitedSignature),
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
    Part(&'a crate::kernel::typed::Typed),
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
    pub fn part(part: &'a crate::kernel::typed::Typed) -> Self {
        Self(Shows::Part(part))
    }

    /// The type a rule gave the term.
    pub fn of_type(type_: Value) -> Self {
        Self(Shows::Type(type_))
    }
}

impl<'s> Typing<'s> {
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
        if self.state().region().depth(environment) != self.work().unknown_depth(unknown) {
            return Err(Wrong::malformed());
        }
        self.entries_mut().make(
            unknown,
            Entry::Of {
                type_,
                environment,
                refined,
            },
        );
        Ok(())
    }

    /// Owes the comparison of a value a node states that waits on an
    /// open entry with the entry written in its place, which the driver
    /// asks again once that one is given (`take_owed`): the two are one
    /// once both are known.
    pub(crate) fn stated_waits_on(
        &mut self,
        entry: Unknown,
        written: Value,
        value: Value,
        on: Unknown,
    ) {
        let comparison = self.comparison_to_fit(written, value);
        self.owe_told(comparison, Some(on), Some(entry));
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
        self.entries_mut()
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

    /// The entries the rules made since this was last asked, in the
    /// order made, given up or not: whoever drives keeps what it knows of
    /// each by its number. O(1) beside the list.
    pub(crate) fn take_made(&mut self) -> Vec<Made> {
        std::mem::take(&mut self.entries_mut().made)
    }

    /// The questions of a kind that wait, kept since this was last asked,
    /// in the order asked: whoever drives asks each again once what it
    /// waits on is given (`kind_asked`). An attempt given up takes back
    /// those it kept. O(1) beside the list.
    pub fn take_kinds_waiting(&mut self) -> Vec<KindWaits> {
        std::mem::take(&mut self.entries_mut().kinds_waiting)
    }

    /// The entries given a value since this was last asked, in the order
    /// given: what waits on each may go on. An attempt given up takes back
    /// those it gave. O(1) beside the list.
    pub fn take_given(&mut self) -> Vec<Unknown> {
        std::mem::take(&mut self.entries_mut().told)
    }

    /// How many entries of a type are open: made, not given up, and given
    /// no value. O(1).
    pub(crate) fn entries_open(&self) -> usize {
        self.entries().open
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
        let Entry::Of { .. } = self.entries().row(unknown) else {
            return Err(Wrong::Given(Given::NotOpen));
        };
        if self.work().solution(unknown).is_some() {
            return Err(Wrong::Given(Given::Twice));
        }
        self.entries_mut().give_up(unknown);
        Ok(())
    }

    /// Whether an entry was given up: made in an attempt given up, or
    /// given up as no term holds it (`give_up_entry`). Nothing may give
    /// it a value, and no stage answers for it. O(1).
    pub fn entry_given_up(&self, unknown: Unknown) -> bool {
        matches!(self.entries().row(unknown), Entry::GivenUp)
    }

    /// The level of the binder of a local, where the local is in an
    /// environment: the value there at that level is the local. None for
    /// a local no writer bound. O(the frames inside the one that holds
    /// the level).
    pub(crate) fn level_in(
        &self,
        local: crate::value::Local,
        environment: Environment,
    ) -> Option<BinderLevel> {
        let level = self.state().region()[local].level()?;
        (self.state().region().at_level(environment, level) == Some(Value::Local(local)))
            .then_some(level)
    }

    /// The level of the binder of a local in scope: in the scope of an
    /// entry, or where the writer stands now. O(the frames walked).
    pub fn local_level(
        &mut self,
        local: crate::value::Local,
        seen_from: Option<Unknown>,
    ) -> Option<BinderLevel> {
        let environment = match seen_from {
            None => self.work().environment_now(),
            Some(unknown) => self.entry_environment(unknown)?,
        };
        self.level_in(local, environment)
    }

    /// How many values the scope of an entry of a type holds; none for
    /// an entry of no type. O(1).
    pub fn scope_depth(&self, unknown: Unknown) -> Option<Depth> {
        Some(
            self.state()
                .region()
                .depth(self.entry_environment(unknown)?),
        )
    }

    /// The local at a level of the scope of an entry of a type, where the
    /// value there is one. O(the frames walked).
    // tidy(as_it_stands): a variable in scope, the local its binder made
    pub fn scope_local(&self, unknown: Unknown, level: BinderLevel) -> Option<crate::value::Local> {
        let environment = self.entry_environment(unknown)?;
        self.state()
            .region()
            .at_level(environment, level)?
            .as_it_stands()
            .local()
    }

    /// Whether the scope of an entry is the scope now, or one it goes
    /// on from: the writer stands where every value of its environment
    /// is. False for an entry of no type. O(the frames walked).
    pub(crate) fn scope_open(&mut self, unknown: Unknown) -> bool {
        let now = self.work().environment_now();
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
        let region = self.state().region();
        let Some(innermost) = region.depth(outer).innermost() else {
            return true;
        };
        let value = region.at_level(outer, innermost);
        value.is_some() && region.at_level(inner, innermost) == value
    }

    /// The environment of the scope of an open entry of a type. O(1).
    pub fn entry_environment(&self, unknown: Unknown) -> Option<Environment> {
        self.entries().environment(unknown)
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
    pub(crate) fn give_entry(
        &mut self,
        unknown: Unknown,
        value: Inferable,
        showing: Showing<'_>,
    ) -> Result<(), Refusal> {
        let (type_, environment, refined) = self.open_entry(unknown, value.term())?;
        let shown = match showing.0 {
            Shows::Nothing => {
                self.refined_as(refined, |check| {
                    check.checked_given(unknown, value, type_, environment)
                })?;
                return self.read_where_it_stood(
                    unknown,
                    value.term(),
                    type_,
                    (environment, refined),
                );
            }
            // A part made under a refinement the entry was not made under
            // may be of its type only where that refinement holds.
            Shows::Part(part) => {
                part.made.environment == environment
                    && part.type_ == type_
                    && self.state().region().encloses(part.made.refined, refined)
            }
            Shows::Type(shown) => shown == type_,
        };
        if !shown {
            return Err(Wrong::Given(Given::Type).into());
        }
        self.filled(unknown, value);
        Ok(())
    }

    /// The solution of an entry made under a lambda, read where its hole
    /// stood and taken back, keeping what it captures and nothing else
    /// it logged (`language/syntax.md`, What no lambda captures: a mention
    /// "in what the checker solved there"): the rule of a variable notes
    /// each capture, standing where the hole stood (`count_resumes`). A
    /// capture is of the entry's scope, whose facts are the hypotheses of
    /// the hole. A value given with what shows its type, a part or a type
    /// a rule gave it, was walked by that rule where it stood, which noted
    /// its captures; one given with nothing was read by no rule there.
    /// Nothing for an entry made outside a lambda or in a type
    /// (`entry_made_here`), or whose value is a type. O(the term), once
    /// for each such entry.
    ///
    /// # Errors
    ///
    /// What reading the term refuses, and `Malformed` where it waits,
    /// which the read of the same term before it rules out (above).
    fn read_where_it_stood(
        &mut self,
        unknown: Unknown,
        value: Term,
        type_: Value,
        (environment, refined): (Environment, Option<Refinement>),
    ) -> Result<(), Refusal> {
        let Some(stood) = self.entry_stood(unknown) else {
            return Ok(());
        };
        // An entry whose value is a type stands where a type is, as the
        // motive of a `match` the checker finds: a mention there is no
        // capture.
        if self.settled_head(type_)?.sort_parts().is_some() {
            return Ok(());
        }
        let noted = self.captures_noted();
        let trial = self.checkpoint();
        let resumed = self.count_resumes(&stood);
        let read = self.refined_as(refined, |check| {
            check.read_at(value, environment, ReadAs::Checked(type_), false)
        });
        self.count_resumed(resumed);
        let captures = self.captures_since(noted);
        self.rollback(trial);
        self.captures_kept(captures, &stood, (environment, refined));
        match read {
            Ok(_) => Ok(()),
            Err(Refusal::Stuck(_)) => Err(Wrong::malformed().into()),
            Err(refusal @ (Refusal::Wrong(_) | Refusal::Differs(..))) => Err(refusal),
        }
    }

    /// Gives an entry a term its check against the entry's type in the
    /// entry's environment shows of that type (`shown`).
    fn checked_given(
        &mut self,
        unknown: Unknown,
        value: Inferable,
        type_: Value,
        environment: Environment,
    ) -> Result<(), Refusal> {
        let waits = self.shown(value.term(), environment, type_)?;
        self.filled(unknown, value);
        if waits.is_some() {
            self.recheck_at_end(unknown);
        }
        Ok(())
    }

    /// Whether a term is of a type in an environment, by the driver
    /// of a finished term, asked aside: everything the check made and logged is taken
    /// back, and the writer stands where it stood. What the rules of the
    /// term ask of classes is judged before that, as the class of a type
    /// given for a `proposition Type` binder; the answer is an unknown
    /// one of them waits on, where one does. O(the term).
    ///
    /// # Errors
    ///
    /// `Given::Type` where the term is of another type, what else checking
    /// it refuses, the bound of the check, and the unknown the check waits
    /// on, which is no value of the region and so leaves the check.
    pub(crate) fn shown(
        &mut self,
        value: Term,
        environment: Environment,
        type_: Value,
    ) -> Result<Option<Unknown>, Refusal> {
        let trial = self.checkpoint();
        let owing = self.owing_now();
        // A value given is checked here, and a comparison that waits says
        // what it waits on: none is handed back.
        let read = self
            .read_at(value, environment, ReadAs::Checked(type_), false)
            .and_then(|_| self.owed_since(owing));
        // A term that stands is a term of the block: the facts about
        // levels its reading asked are the block's.
        match read {
            Ok(_) => self.rollback_keeping_levels(trial),
            Err(_) => self.rollback(trial),
        }
        match read.map_err(Refusal::bare) {
            Ok(waits) => Ok(waits),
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
        } = self.entries().row(unknown)
        else {
            return Err(Wrong::Given(Given::NotOpen));
        };
        if self.work().solution(unknown).is_some() {
            return Err(Wrong::Given(Given::Twice));
        }
        let depth = self.work().unknown_depth(unknown);
        if !depth.encloses(self.work().free_range(value)) {
            return Err(Wrong::Given(Given::OutOfScope));
        }
        Ok((type_, environment, refined))
    }

    /// Writes the value of an entry and notes it given, for a checkpoint
    /// to take back: the one writer of a value, behind `give_entry` and
    /// `give_part`. O(1).
    fn filled(&mut self, unknown: Unknown, value: Inferable) {
        self.work_mut().fill(unknown, value);
        self.noted_given(unknown);
    }

    /// Notes an entry given, for a checkpoint to take back. O(1).
    fn noted_given(&mut self, unknown: Unknown) {
        let attempts = self.attempts();
        self.entries_mut().note_given(unknown, attempts);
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
    ///
    /// `written_back` says whether the term was written back from values
    /// rules made, which compared their parts already: a comparison its
    /// reading leaves blocked is then handed back (`Waiting::handed_back`),
    /// and otherwise it says what it waits on. The driver keeps it for the
    /// walk it runs, and this and `operand_read` alone set it.
    pub(crate) fn read_at(
        &mut self,
        term: Term,
        environment: Environment,
        read: ReadAs,
        written_back: bool,
    ) -> Result<crate::kernel::typed::Typed, Refusal> {
        let around = std::mem::replace(&mut self.reading_back, written_back);
        self.enter_erased();
        self.reading_back(true);
        let typed = match read {
            ReadAs::Checked(expected) => self.check_term(term, environment, expected),
            ReadAs::Inferred => self.infer_written(term, environment),
            ReadAs::Operand(expected) => self.operand_read(term, environment, Some(expected)),
            ReadAs::Signature(signature) => self.infer_signature(term, environment, signature),
        };
        if let Ok(typed) = &typed {
            self.stands_inside(typed);
        }
        self.reading_back(false);
        self.leave();
        self.reading_back = around;
        typed
    }

    /// Reads a value written back as an operand where the part stands:
    /// inferred where its class is that of a term whose type the rules
    /// find, and checked against the type expected otherwise: what its
    /// comparisons leave blocked is handed back, as `read_at` says.
    // tidy(decides inferable): how a term written back as an operand is read, inferred or checked,
    // which writes nothing
    pub(crate) fn operand_read(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value>,
    ) -> Result<crate::kernel::typed::Typed, Refusal> {
        let around = std::mem::replace(&mut self.reading_back, true);
        let typed = match (self.work().inferable(term), expected) {
            (Ok(inferable), _) => self
                .infer(inferable, environment)
                .map(crate::kernel::typed::Typed::from),
            (Err(term), Some(expected)) => self.check_term(term, environment, expected),
            (Err(term), None) => self.infer_written(term, environment),
        };
        self.reading_back = around;
        typed
    }

    /// Gives an entry the writer made to stand for a term under fewer
    /// binders (`Work::raise`), which the builder solved to that term as
    /// it made it, of the class of the term: its row is the term's type
    /// in the term's environment, and what typed the term there shows it
    /// (a part, a statement a rule wrote), so the term is not read again.
    /// It is new, so it is open, and the raise made it at the term's own
    /// depth. O(1).
    pub(crate) fn give_part(&mut self, unknown: Unknown, type_: Value, environment: Environment) {
        // Given at once, so no solution is ever written over its depth:
        // its row is the part's, and `entry_made`'s check is for an entry
        // that stays open.
        let refined = self.refinement();
        self.entries_mut().make(
            unknown,
            Entry::Of {
                type_,
                environment,
                refined,
            },
        );
        self.noted_given(unknown);
    }
}
