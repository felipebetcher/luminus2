//! Typing as a part and a view: what the rules of typing keep
//! (`TypingKept`: what each binding holds that may not end and what it
//! leans on, the bodies in work with the mentions termination logs, the
//! comparisons owed, the levels of the fields of a constructor typed,
//! and whether the driver of a finished term reads a term written back)
//! is a field of the check (`luminus_rules`, `Check`), side by side with
//! the parts beneath, and the view of typing (`Typing`) borrows every
//! part. The mark of the whole check is made here, over the parts the
//! view holds, in one function that names each (`mark_whole`): the
//! writer above keeps nothing an attempt takes back.
//!
//! **An attempt is a bracket.** What the rules or their driver try and
//! may take back is run by one function, given the driver and its code,
//! that marks the check and the driver's own state, runs the code, and
//! keeps what it did or takes it back as the code answers, on every path
//! (`attempt`, `commit_if_ok`, `probe`, `attempts`), as rustc's
//! `commit_if_ok` and `probe` (`rustc_infer`, `snapshot`). The marks of
//! an attempt live on the frame of its bracket, and only the brackets
//! mark the check (`Stood`). So no attempt is left open, none is ended
//! out of turn, and a view of the check made before one cannot be read
//! after it took back what the view read.
//!
//! **The order at the boundary.** The driver takes what the rules told
//! it before the rules are marked (`Driver::before_attempt`): a queue the
//! rules fill is marked by its length, which is right only where it is
//! empty. Then the rules are marked, and then the driver. An attempt ends
//! in the reverse order: the driver's state first, then the rules, then
//! what the driver keeps beside the rules follows them
//! (`Driver::after_given_up`). An attempt opens a bracket of the count
//! (`bracket_opens`) before the count is marked, so a statement that ends
//! inside it is refused (`LeftOpen`).
//!
//! **A stack of attempts.** A search that backtracks over a list of
//! choices keeps the attempts of the choices taken open across its loop
//! (`attempts`): the stack holds the driver, so no bracket opened inside
//! the loop's code can reach the stack while it is open, and the stack
//! ends every attempt it holds where the search answers.
//!
//! Time: a mark costs the depth of the walk and the region's mark,
//! taking back O(1) for each cell, answer and value made since, and
//! keeping O(1) for each layer. Space: what the layers keep, and the
//! marks of each attempt open.

use crate::kernel::steps::brackets::Driver;
use luminus_rules_block_in_work::builder::Writer;
use luminus_rules_block_in_work::entries::Entries;
use luminus_rules_block_in_work::kept::WorkKept;
pub use luminus_rules_block_in_work::layer::Levels;
use luminus_rules_block_in_work::layer::{HoldsWork, Layer, ReadsWork, Steps, WorkMark, Working};
use luminus_rules_conversion::kept::ConversionMark;
use luminus_rules_conversion::layer::Converting;
use luminus_rules_use_count::layer::{Counting, HoldsCounting};
use luminus_rules_use_count::log::{CountKept, CountKeptMark, Opened};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_structures::Map;
use luminus_structures::Part;
use luminus_terms::Term;

use crate::evaluate::State;
use crate::kernel::memos::{TypingMemos, TypingMemosMark};
use crate::kernel::steps::owed::{Owing, OwingMark};
use crate::kernel::termination::bodies::{Bodies, BodiesMark};
use crate::kernel::termination::holds::{HeldInWork, HeldInWorkMark};
use crate::kernel::termination::recursion::{Recursion, RecursionMark};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::kept::ConversionKept;
use luminus_rules_conversion::level::Found;

/// What the rules of typing keep: one part, marked whole by an attempt
/// where an attempt takes it back.
pub struct TypingKept {
    /// What the rules of typing keep beside the values (`memos.rs`).
    memos: TypingMemos,
    /// Where the walk stands among the bodies in work (`bodies.rs`).
    bodies: Bodies,
    /// The mentions, in the bodies in work, of definitions whose cycle
    /// of calls is not whole, and what else termination logs for the
    /// check of a member (`recursion.rs`).
    recursion: Recursion,
    /// What the parts walked in work hold that may not end (`holds.rs`).
    held: HeldInWork,
    /// The comparisons the walk went on past while conversion left them
    /// blocked (`owed.rs`).
    owing: Owing,
    /// The level of the sort of each binder of each type of a constructor
    /// a rule typed for a block being written, by its term: the rule of
    /// the constructor reads it where the constructor is declared
    /// (`declare_constructor`).
    // tidy(table): no answer: the levels a rule typed for the binders of each type of a
    // constructor, by its term, handed to the rule that declares the constructor; each typing
    // writes them anew
    field_levels: Map<Term, Vec<Found>>,
    /// Whether the driver of a finished term reads a term written back
    /// from values, whose parts the rules that made the values compared
    /// already: a comparison it leaves blocked is owed, and told to
    /// whoever runs the rules (`Waiting::handed_back`). Set by `read_at`
    /// and `operand_read` alone, for the walk they run.
    reading_back: bool,
    /// The `type` of the statement in work that has its last constructor
    /// and whose stated class is not asked yet (`Forming::ends`): the end
    /// of the statement reads it, and no attempt takes it back.
    judging: Option<luminus_terms::Member>,
    /// Each `type` whose class and proposition were not final when it
    /// had its last constructor: they are asked where the block ends
    /// (`former_ends`), which no attempt takes back.
    formers_owed: Vec<luminus_terms::Member>,
    /// The first refusal of what a declaration's class asks
    /// (`declared_class`) or of what a `type`'s stated class and
    /// proposition ask (`Formed::judged`), with the former where it is
    /// one: the rules answer it to their driver, and the end of the
    /// block refuses by it whatever the driver did with it. Asked where
    /// a statement is declared, which no attempt cuts.
    declaration_refused: Option<(Option<luminus_terms::Member>, Wrong)>,
    /// How many mentions of members of the block in work a value
    /// written back wrote (`quote.rs`): no rule wrote those, so whoever
    /// hands such a value to a rule has it read (`Check::written_back`).
    own_written: u64,
}

/// Typing at work: every part of the check, since a rule of typing reads
/// and writes each of them and marks them all as an attempt opens. Made
/// by whoever holds them (`HoldsTyping`), in O(1), and never stored.
pub struct Typing<'c, 's> {
    /// The writer of the block in work.
    pub(crate) writer: &'c mut Writer<'s>,
    /// The machine of evaluation and the region.
    pub(crate) machine: &'c mut State<'s>,
    /// The open entries of the block in work.
    pub(crate) entries: &'c mut Entries,
    /// What the layer of work keeps: the limits, the attempts, the rows.
    pub(crate) work: &'c mut WorkKept<'s>,
    /// What conversion keeps.
    pub(crate) conversion: &'c mut ConversionKept<'s>,
    /// What the count keeps.
    pub(crate) count: &'c mut CountKept,
    /// What typing keeps.
    pub(crate) kept: &'c mut TypingKept,
}

/// What holds the parts typing reads, and lends them as the view
/// (`Typing`): the layer of typing, the layers above it, a driver, and
/// the view itself. A view is made in O(1).
pub trait HoldsTyping<'s> {
    /// The view of typing, from the parts held.
    fn typing(&mut self) -> Typing<'_, 's>;
}

/// What the layer of typing lends the layers of the rules above it and
/// no one else: what typing keeps, for a read or a write that names
/// that part alone. `luminus_rules` does not re-export it. O(1).
pub trait HoldsTypingKept {
    /// What typing keeps, read.
    fn typing_kept(&self) -> &TypingKept;
    /// What typing keeps.
    fn typing_kept_mut(&mut self) -> &mut TypingKept;
}

/// Where the check stood as an attempt opened: the marks of every layer.
/// The brackets of this module mark the check and end each mark on its
/// frame (`attempt`, `attempts`); the one other is the mark the end of a
/// block keeps and ends where the block is frozen (`Typing::mark_whole`,
/// `luminus_rules`, `Judged`). No driver can name one.
#[must_use]
pub struct Stood<'s> {
    work: WorkMark<'s>,
    conversion: ConversionMark,
    count: CountKeptMark,
    typing: TypingKeptMark,
}

/// Where what typing keeps stood at a mark.
pub struct TypingKeptMark {
    memos: TypingMemosMark,
    bodies: BodiesMark,
    recursion: RecursionMark,
    held: HeldInWorkMark,
    owing: OwingMark,
    own_written: u64,
}

impl TypingKept {
    /// What typing keeps at the start of a check: nothing.
    #[must_use]
    pub fn new() -> Self {
        Self {
            memos: TypingMemos::new(),
            bodies: Bodies::new(),
            recursion: Recursion::new(),
            held: HeldInWork::new(),
            owing: Owing::default(),
            field_levels: Map::default(),
            reading_back: false,
            judging: None,
            formers_owed: Vec::new(),
            declaration_refused: None,
            own_written: 0,
        }
    }
}

impl Default for TypingKept {
    fn default() -> Self {
        Self::new()
    }
}

/// What typing keeps marks itself: what an attempt takes back of it.
/// Each field is named here, so one added does not compile until it says
/// how it comes back. O(1) to mark; O(what was kept since) to take back.
impl Part for TypingKept {
    type Mark = TypingKeptMark;

    fn mark(&mut self) -> TypingKeptMark {
        let Self {
            memos,
            bodies,
            recursion,
            held,
            owing,
            // Read by the term of a type a rule typed: a term of an
            // attempt given up is declared nowhere.
            field_levels: _,
            // Set and cleared around one reading, which no attempt cuts.
            reading_back: _,
            // Read where the statement ends, which no attempt cuts.
            judging: _,
            formers_owed: _,
            declaration_refused: _,
            own_written,
        } = self;
        TypingKeptMark {
            memos: memos.mark(),
            bodies: bodies.mark(),
            recursion: recursion.mark(),
            held: held.mark(),
            owing: owing.mark(),
            own_written: *own_written,
        }
    }

    fn keep(&mut self, mark: TypingKeptMark) {
        let TypingKeptMark {
            memos,
            bodies,
            recursion,
            held,
            owing,
            own_written: _,
        } = mark;
        self.memos.keep(memos);
        self.bodies.keep(bodies);
        self.recursion.keep(recursion);
        self.held.keep(held);
        self.owing.keep(owing);
    }

    fn back(&mut self, mark: TypingKeptMark) {
        let TypingKeptMark {
            memos,
            bodies,
            recursion,
            held,
            owing,
            own_written,
        } = mark;
        self.memos.back(memos);
        self.bodies.back(bodies);
        self.recursion.back(recursion);
        self.held.back(held);
        self.owing.back(owing);
        self.own_written = own_written;
    }
}

/// The mark of the whole check, for the layers of the rules alone: a
/// bracket (`attempt`) and the end of a block (`luminus_rules`, `Judged`)
/// make one. `luminus_rules` does not re-export it, so no driver marks
/// the check but through a bracket.
pub trait WholeMarkForRules<'s> {
    /// Marks the state of the check, to come back to with `back_to` or
    /// `keep_since`. Marks nest: the last one made is the first one
    /// ended. Every part is named here, and each part names every field
    /// of its own in its mark, so one added does not compile until it
    /// says how it comes back. O(the depth of the walk), and what the
    /// region's mark costs.
    fn mark_whole(&mut self) -> Stood<'s>;

    /// Keeps what was done since a mark.
    fn keep_since(&mut self, stood: Stood<'s>);

    /// Gives up what was done since a mark, whatever ended it, a refusal
    /// included: the cells forced and the answers kept since are emptied,
    /// in O(1) each, every value made since is released and must not be
    /// used again, the facts about levels kept since are forgotten unless
    /// `levels` keeps them (for a term read aside that stands in the
    /// block, whose levels are those its reading asked, `Check::shown`),
    /// the open entries made since are given up and those given a value
    /// since are open again, the binders the writer opened since are
    /// closed with no term and it stands where it stood, and the rest of
    /// the check is as it was. The steps spent stay spent.
    fn back_to(&mut self, stood: Stood<'s>, levels: Levels);
}

/// The one function over the parts: the view holds every part of the
/// check, and each is named here. Two pieces read a part beside their
/// own, each in its own order: the open entries are given back through
/// the writer (`Working::back`), and the answers beside the region are
/// marked with the region (`ConversionKept::mark`). An attempt ends in
/// the reverse of the order it marked, from typing down to work.
impl<'s> WholeMarkForRules<'s> for Typing<'_, 's> {
    fn mark_whole(&mut self) -> Stood<'s> {
        let Self {
            writer,
            machine,
            entries,
            work,
            conversion,
            count,
            kept,
        } = self;
        let work = Working {
            writer,
            machine,
            entries,
            kept: work,
        }
        .mark();
        Stood {
            work,
            conversion: conversion.mark(machine),
            count: count.mark(),
            typing: kept.mark(),
        }
    }

    fn back_to(&mut self, stood: Stood<'s>, levels: Levels) {
        let Stood {
            work,
            conversion,
            count,
            typing,
        } = stood;
        self.kept.back(typing);
        self.count.back(count);
        self.conversion.back(self.machine, conversion, levels);
        self.working().back(work);
    }

    fn keep_since(&mut self, stood: Stood<'s>) {
        let Stood {
            work,
            conversion,
            count,
            typing,
        } = stood;
        self.conversion.keep(self.machine, conversion);
        self.working().keep(work);
        self.count.keep(count);
        self.kept.keep(typing);
    }
}

/// The parts of what typing keeps, each written by the methods of its
/// own module, lent here.
impl TypingKept {
    /// What the rules of typing keep beside the values.
    pub(crate) fn memos(&self) -> &TypingMemos {
        &self.memos
    }

    /// What the rules of typing keep beside the values, to keep more.
    pub(crate) fn memos_mut(&mut self) -> &mut TypingMemos {
        &mut self.memos
    }

    /// Where the walk stands among the bodies in work.
    pub(crate) fn bodies(&self) -> &Bodies {
        &self.bodies
    }

    /// Where the walk stands among the bodies in work, to move it.
    pub(crate) fn bodies_mut(&mut self) -> &mut Bodies {
        &mut self.bodies
    }

    /// What termination logs for the check of a member.
    pub(crate) fn recursion(&self) -> &Recursion {
        &self.recursion
    }

    /// What termination logs for the check of a member, to log more.
    pub(crate) fn recursion_mut(&mut self) -> &mut Recursion {
        &mut self.recursion
    }

    /// What the parts walked in work hold that may not end.
    pub(crate) fn held(&self) -> &HeldInWork {
        &self.held
    }

    /// What the parts walked in work hold that may not end, to change it.
    pub(crate) fn held_mut(&mut self) -> &mut HeldInWork {
        &mut self.held
    }

    /// The comparisons the walk went on past.
    pub(in crate::kernel) fn owing(&self) -> &Owing {
        &self.owing
    }

    /// The comparisons the walk went on past, to owe more or discharge.
    pub(in crate::kernel) fn owing_mut(&mut self) -> &mut Owing {
        &mut self.owing
    }

    /// Keeps the level of the sort of each binder of a type of a
    /// constructor a rule typed, by its term. O(1) expected.
    pub(crate) fn keep_field_levels(&mut self, term: Term, levels: Vec<Found>) {
        self.field_levels.insert(term, levels);
    }

    /// Whether the driver of a finished term reads a term written back.
    pub(crate) fn reading_back(&self) -> bool {
        self.reading_back
    }

    /// Says whether the driver of a finished term reads a term written
    /// back, and gives what was said before.
    pub(crate) fn reads_back(&mut self, reading_back: bool) -> bool {
        std::mem::replace(&mut self.reading_back, reading_back)
    }

    /// The `type` of the statement in work has its last constructor, and
    /// its stated class is asked where the statement ends. O(1).
    pub(crate) fn judging_begins(&mut self, former: luminus_terms::Member) {
        self.judging = Some(former);
    }

    /// The class and proposition of a `type` are asked where the block
    /// ends. O(1).
    pub(crate) fn former_owed(&mut self, former: luminus_terms::Member) {
        self.formers_owed.push(former);
    }

    /// A value written back wrote a mention of a member of the block in
    /// work. O(1).
    pub(in crate::kernel) fn wrote_own(&mut self) {
        self.own_written += 1;
    }

    /// Each `type` whose class and proposition are asked where the block
    /// ends, taken.
    pub fn take_formers_owed(&mut self) -> Vec<luminus_terms::Member> {
        std::mem::take(&mut self.formers_owed)
    }

    /// Keeps the first refusal of a declaration (`declaration_refused`).
    /// O(1).
    pub(crate) fn declaration_refuses(
        &mut self,
        former: Option<luminus_terms::Member>,
        refusal: &Refusal,
    ) {
        let wrong = refusal.where_nothing_waits();
        self.declaration_refused = self.declaration_refused.or(Some((former, wrong)));
    }

    /// The first refusal of a declaration, taken (`declaration_refused`).
    pub fn take_declaration_refused(&mut self) -> Option<(Option<luminus_terms::Member>, Wrong)> {
        self.declaration_refused.take()
    }

    /// The statement in work ended: no `type` of the next waits to have
    /// its stated class asked. O(1).
    pub fn judging_ended(&mut self) {
        self.judging = None;
    }

    /// The statement in work ended: no body was begun in the next yet.
    pub fn take_first_body(&mut self) -> Option<luminus_terms::Member> {
        self.bodies.take_first_body()
    }

    /// The level of the sort of each binder of a type of a constructor a
    /// rule typed, by its term (`field_levels`). O(1) expected.
    pub(crate) fn field_levels_of(&self, term: Term) -> Vec<Found> {
        self.field_levels.get(&term).cloned().unwrap_or_default()
    }

    /// An unknown that stands for a part whose walk waits: its walk gives
    /// the part before the block ends, or the block is refused. O(1).
    pub fn walk_waits_for(&mut self, unknown: luminus_terms::Unknown) {
        self.held.walk_waits(unknown);
    }

    /// Keeps the members a provisional binding leans on (`memos.rs`).
    pub fn lean_binding(
        &mut self,
        local: crate::value::Local,
        members: &[luminus_rules_block_in_work::entries::Leaned],
    ) {
        self.memos.lean(local, members);
    }

    /// The members a provisional binding leans on, taken (`memos.rs`).
    pub fn take_leaned(
        &mut self,
        local: crate::value::Local,
    ) -> Option<Vec<luminus_rules_block_in_work::entries::Leaned>> {
        self.memos.take_leaned(local)
    }
}

impl HoldsTypingKept for Typing<'_, '_> {
    #[inline]
    fn typing_kept(&self) -> &TypingKept {
        self.kept
    }
    #[inline]
    fn typing_kept_mut(&mut self) -> &mut TypingKept {
        self.kept
    }
}

/// The view of typing over the parts of work and what conversion, the
/// count and typing keep, lent by whoever holds them: the check, or the
/// writer's view. Whoever drives the rules cannot name this function,
/// nor reach the parts. O(1).
#[inline]
pub fn typing_of<'c, 's>(
    working: Working<'c, 's>,
    conversion: &'c mut ConversionKept<'s>,
    count: &'c mut CountKept,
    kept: &'c mut TypingKept,
) -> Typing<'c, 's> {
    let Working {
        writer,
        machine,
        entries,
        kept: work,
    } = working;
    Typing {
        writer,
        machine,
        entries,
        work,
        conversion,
        count,
        kept,
    }
}

/// The view holds the parts of the layer of work, and lends them as the
/// layer does.
impl<'s> ReadsWork<'s> for Typing<'_, 's> {
    #[inline]
    fn work(&self) -> &Writer<'s> {
        self.writer
    }
    #[inline]
    fn state(&self) -> &State<'s> {
        self.machine
    }
    #[inline]
    fn entries(&self) -> &Entries {
        self.entries
    }
    #[inline]
    fn work_kept(&self) -> &WorkKept<'s> {
        self.work
    }
}

impl<'s> HoldsWork<'s> for Typing<'_, 's> {
    #[inline]
    fn working(&mut self) -> Working<'_, 's> {
        Working {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            kept: self.work,
        }
    }
    #[inline]
    fn work_mut(&mut self) -> &mut Writer<'s> {
        self.writer
    }
    #[inline]
    fn state_mut(&mut self) -> &mut State<'s> {
        self.machine
    }
    #[inline]
    fn entries_mut(&mut self) -> &mut Entries {
        self.entries
    }
    #[inline]
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s> {
        self.work
    }
}

/// A view lends itself again, for code generic over what holds the parts.
impl<'s> HoldsTyping<'s> for Typing<'_, 's> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        Typing {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            work: self.work,
            conversion: self.conversion,
            count: self.count,
            kept: self.kept,
        }
    }
}

impl<'s> Layer<'s> for Typing<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_rules_block_in_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> luminus_rules_conversion::layer::HoldsConverting<'s> for Typing<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        luminus_rules_conversion::layer::converting_of(
            Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
        )
    }
}

impl<'s> luminus_rules_use_count::layer::HoldsCounting<'s> for Typing<'_, 's> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        luminus_rules_use_count::layer::counting_of(
            Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
            self.count,
        )
    }
}

impl luminus_rules_use_count::layer::ReadsCountKept for Typing<'_, '_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        self.count
    }
}

impl luminus_rules_use_count::layer::HoldsCountKept for Typing<'_, '_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        self.count
    }
}

/// What an attempt walks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Something tried, kept or given up as it answers.
    Trial,
    /// A part whose failure is said: its driver gives it up only where
    /// the walk said an error, which the note of the errors says
    /// (`ErrorsSaid`), so the block is refused (`luminus_checker_state`,
    /// `failing`). A member written inside it may end inside it
    /// (`Check::member_ends`). A driver that gives such an attempt up with
    /// no error said leaves a member that ended inside it reading entries
    /// given up, which the freeze refuses: the block is refused either
    /// way.
    Part,
}

/// How an attempt ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    /// What it did stays.
    Keep,
    /// What it did is taken back, the facts about levels kept since as
    /// `Levels` says.
    GiveUp(Levels),
}

/// An attempt open: the bracket it opened and the marks of the rules
/// and of the driver.
struct Open<'s, M> {
    opened: Opened,
    rules: Stood<'s>,
    driver: M,
}

impl<'s, M> Open<'s, M> {
    fn opens<D: Driver<'s, Mark = M>>(driver: &mut D, kind: Kind) -> Self {
        driver.before_attempt();
        let mut check = driver.typing();
        let opened = check.counting().bracket_opens();
        let rules = check.mark_whole();
        if kind == Kind::Part {
            check.working().innermost_attempt_is_a_part();
        }
        Self {
            opened,
            rules,
            driver: driver.attempt_marks(),
        }
    }

    fn ends<D: Driver<'s, Mark = M>>(self, driver: &mut D, end: End) {
        let Self {
            opened,
            rules,
            driver: own,
        } = self;
        driver.attempt_ends();
        match end {
            End::Keep => {
                driver.attempt_kept(own);
                driver.typing().keep_since(rules);
            }
            End::GiveUp(levels) => {
                driver.attempt_given_up(own);
                driver.typing().back_to(rules, levels);
                driver.after_given_up();
            }
        }
        driver.typing().counting().bracket_closes(opened);
    }
}

/// Runs `body` as an attempt of `kind`, which answers how it ends: kept,
/// or given up. O(the parts marked) beside `body`.
pub fn attempt<'s, D: Driver<'s>, T>(
    driver: &mut D,
    kind: Kind,
    body: impl FnOnce(&mut D) -> (End, T),
) -> T {
    let open = Open::opens(driver, kind);
    let (end, answer) = body(driver);
    open.ends(driver, end);
    answer
}

/// Runs `body` as an attempt kept where it answers `Ok` and given up
/// where it answers `Err`.
///
/// # Errors
///
/// What `body` answers.
pub fn commit_if_ok<'s, D: Driver<'s>, T, E>(
    driver: &mut D,
    body: impl FnOnce(&mut D) -> Result<T, E>,
) -> Result<T, E> {
    attempt(driver, Kind::Trial, |driver| {
        let answer = body(driver);
        let end = match answer {
            Ok(_) => End::Keep,
            Err(_) => End::GiveUp(Levels::Back),
        };
        (end, answer)
    })
}

/// Runs `body` as an attempt given up whatever it answers: a question
/// asked aside, which leaves nothing in the check.
pub(crate) fn probe<'s, D: Driver<'s>, T>(driver: &mut D, body: impl FnOnce(&mut D) -> T) -> T {
    attempt(driver, Kind::Trial, |driver| {
        (End::GiveUp(Levels::Back), body(driver))
    })
}

/// Runs `body` with a stack of attempts it opens and gives up one at a
/// time, as a search that backtracks over a list of choices does. Where
/// `body` answers, every attempt still open is ended as it says,
/// innermost first. The stack holds the driver and is lent to `body`
/// alone: nothing else makes one, and none outlives `body`.
// tidy(handed_code): a bracket whose code is given the stack that holds the driver, so no bracket
// opened inside the code reaches the stack, and every attempt of the stack is ended on every path
pub fn attempts<'s, D: Driver<'s>, T>(
    driver: &mut D,
    body: impl FnOnce(&mut Stack<'_, 's, D>) -> (End, T),
) -> T {
    let mut stack = Stack {
        driver,
        open: Vec::new(),
    };
    let (end, answer) = body(&mut stack);
    let Stack { driver, open } = stack;
    for open in open.into_iter().rev() {
        open.ends(driver, end);
    }
    answer
}

/// The attempts `attempts` lends its body, the last opened on top, with
/// the driver they are attempts of: the body reaches the driver through
/// the stack (`Deref`), so while code it runs holds the driver, no
/// attempt of the stack can open or end.
pub struct Stack<'a, 's, D: Driver<'s>> {
    driver: &'a mut D,
    open: Vec<Open<'s, D::Mark>>,
}

impl<'s, D: Driver<'s>> Stack<'_, 's, D> {
    /// Opens an attempt on top of those open. O(the parts marked).
    pub fn begin(&mut self) {
        let open = Open::opens(self.driver, Kind::Trial);
        self.open.push(open);
    }

    /// Gives up the attempt on top: what was done since it opened is
    /// taken back. Nothing where none is open.
    pub fn give_up_last(&mut self) {
        if let Some(open) = self.open.pop() {
            open.ends(self.driver, End::GiveUp(Levels::Back));
        }
    }
}

impl<'s, D: Driver<'s>> std::ops::Deref for Stack<'_, 's, D> {
    type Target = D;

    fn deref(&self) -> &D {
        self.driver
    }
}

impl<'s, D: Driver<'s>> std::ops::DerefMut for Stack<'_, 's, D> {
    fn deref_mut(&mut self) -> &mut D {
        self.driver
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait LayerReadsForRules {
    /// How many mentions of members of the block in work the values
    /// written back so far wrote (`quote.rs`): no rule wrote those, so
    /// whoever hands such a value to a rule has it read
    /// (`Check::written_back`). O(1).
    fn own_written(&self) -> u64;

    /// The `type` of the statement in work whose stated class is not
    /// asked yet. O(1).
    fn judging(&self) -> Option<luminus_terms::Member>;

    /// The member whose body the rules began first in the statement in
    /// work. O(1).
    fn first_body(&self) -> Option<luminus_terms::Member>;
}

impl LayerReadsForRules for TypingKept {
    fn own_written(&self) -> u64 {
        self.own_written
    }

    fn judging(&self) -> Option<luminus_terms::Member> {
        self.judging
    }

    fn first_body(&self) -> Option<luminus_terms::Member> {
        self.bodies.first_body()
    }
}
