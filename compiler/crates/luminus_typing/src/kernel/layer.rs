//! The check at the layer of typing: the layer of the count beneath, and
//! what the rules of typing keep: what each binding holds that may not
//! end and what it leans on, the bodies in work with the mentions
//! termination logs, the comparisons owed, the levels of the fields of
//! a constructor typed, and whether the driver of a finished term reads
//! a term written back. A checkpoint of the whole check is made here:
//! the layers above keep nothing an attempt takes back.
//!
//! **The end of a checkpoint cannot be forgotten.** The marks of a
//! checkpoint are kept by the check, innermost last, and its driver holds
//! a token of it. Ending one ends every checkpoint opened inside it that
//! its driver did not end, with the same answer, innermost first: a
//! rollback takes them back with it and a commit keeps them, so a driver
//! that returns early past one, as by `?`, leaves no layer counting an
//! attempt open. A statement that fails takes back each one still open;
//! one that stands refuses one still open (`Check::statement_ends`), since
//! a checkpoint keeps what its attempt did only where its driver commits
//! it. A token whose checkpoint an enclosing end ended ends nothing.
//!
//! **An attempt is a bracket.** What the rules or their driver try and
//! may take back is run by one function, given the driver and its code,
//! that marks the check and the driver's own state, runs the code, and
//! keeps what it did or takes it back as the code answers, on every path
//! (`attempt`, `commit_if_ok`, `probe`, `attempts`), as rustc's
//! `commit_if_ok` and `probe` (`rustc_infer`, `snapshot`). So no attempt
//! is left open, none is ended out of turn, and a view of the check made
//! before one cannot be read after it took back what the view read.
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
//! Time: a checkpoint costs the depth of the walk and the region's
//! checkpoint, a rollback O(1) for each cell, answer and value made
//! since, and a commit O(1). Space: what the layers keep.

use crate::kernel::steps::brackets::Driver;
use luminus_count::for_rules::CountingForRules;
use luminus_count::log::Opened;
use luminus_structures::Map;
use luminus_structures::Part;
use luminus_terms::Term;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::CheckpointPart;
pub use luminus_work::layer::Levels;

use crate::kernel::memos::{TypingMemos, TypingMemosMark};
use crate::kernel::steps::owed::{Owing, OwingMark};
use crate::kernel::termination::recursion::{Recursion, RecursionMark};
use luminus_conversion::level::Found;
use luminus_count::layer::{Counting, CountingMark};
use luminus_work::layer::{Layer, Work};
use luminus_work::run::{Refusal, Wrong};

/// The check at the layer of typing.
// tidy(layer): the fourth layer of the rules, which reaches `Counting`
pub struct Typing<'s> {
    below: Counting<'s>,
    /// What the rules of typing keep beside the values (`memos.rs`).
    pub(crate) typing_memos: TypingMemos,
    /// The bodies in work and the mentions, in them, of definitions whose
    /// cycle of calls is not whole (`termination.rs`).
    pub(crate) recursion: Recursion,
    /// The comparisons the walk went on past while conversion left them
    /// blocked (`owed.rs`).
    pub(super) owing: Owing,
    /// The level of the sort of each binder of each type of a constructor
    /// a rule typed for a block being written, by its term: the rule of
    /// the constructor reads it where the constructor is declared
    /// (`declare_constructor`).
    // tidy(table): no answer: the levels a rule typed for the binders of each type of a
    // constructor, by its term, handed to the rule that declares the constructor; each typing
    // writes them anew
    pub(crate) field_levels: Map<Term, Vec<Found>>,
    /// Whether the driver of a finished term reads a term written back
    /// from values, whose parts the rules that made the values compared
    /// already: a comparison it leaves blocked is owed, and told to
    /// whoever runs the rules (`Waiting::handed_back`). Set by `read_at`
    /// and `operand_read` alone, for the walk they run.
    pub(crate) reading_back: bool,
    /// The `type` of the statement in work that has its last constructor
    /// and whose stated class is not asked yet (`Forming::ends`): the end
    /// of the statement reads it, and no attempt takes it back.
    pub(crate) judging: Option<luminus_terms::Member>,
    /// Each `type` whose class and proposition were not final when it
    /// had its last constructor: they are asked where the block ends
    /// (`former_ends`), which no attempt takes back.
    pub(crate) formers_owed: Vec<luminus_terms::Member>,
    /// The first refusal of what a declaration's class asks
    /// (`declared_class`) or of what a `type`'s stated class and
    /// proposition ask (`Formed::judged`), with the former where it is
    /// one: the rules answer it to their driver, and the end of the
    /// block refuses by it whatever the driver did with it. Asked where
    /// a statement is declared, which no attempt cuts.
    declaration_refused: Option<(Option<luminus_terms::Member>, Wrong)>,
    /// The marks of each checkpoint open, innermost last.
    checkpoints: Vec<Marks<'s>>,
}

/// A checkpoint of a check, to end with `rollback` or `commit` (the top
/// of this module): the attempt it opened, by its serial.
#[must_use]
pub struct Checkpoint<'s> {
    serial: u32,
    of: std::marker::PhantomData<&'s ()>,
}

/// The state of a check to come back to, kept by the check for each
/// checkpoint open (`Typing::checkpoint`).
struct Marks<'s> {
    serial: u32,
    below: CountingMark<'s>,
    memos: TypingMemosMark,
    recursion: RecursionMark,
    owing: OwingMark,
}

impl<'s> Typing<'s> {
    pub(crate) fn new(below: Counting<'s>) -> Self {
        Self {
            below,
            typing_memos: TypingMemos::new(),
            recursion: Recursion::new(),
            owing: Owing::default(),
            field_levels: Map::default(),
            reading_back: false,
            judging: None,
            formers_owed: Vec::new(),
            declaration_refused: None,
            checkpoints: Vec::new(),
        }
    }

    /// Marks the state of the check, to come back to with `rollback`.
    /// Checkpoints nest: the last one made is the first one closed. Each
    /// layer names every field of its own in its mark, so one added does
    /// not compile until it says how it comes back. O(the depth of the
    /// walk), and what the region's checkpoint costs.
    pub fn checkpoint(&mut self) -> Checkpoint<'s> {
        let below = self.below.checkpoint_mark();
        let serial = self.attempt_now();
        let Self {
            below: _,
            typing_memos,
            recursion,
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
            checkpoints,
        } = self;
        checkpoints.push(Marks {
            serial,
            below,
            memos: typing_memos.mark(),
            recursion: recursion.mark(),
            owing: owing.mark(),
        });
        Checkpoint {
            serial,
            of: std::marker::PhantomData,
        }
    }

    /// The marks of a checkpoint, with those of each checkpoint opened
    /// inside it that is still open, innermost first; none where an
    /// enclosing end ended it. O(those).
    fn ended(&mut self, checkpoint: Checkpoint<'s>) -> Vec<Marks<'s>> {
        match self
            .checkpoints
            .iter()
            .rposition(|marks| marks.serial == checkpoint.serial)
        {
            Some(at) => self.checkpoints.drain(at..).rev().collect(),
            None => Vec::new(),
        }
    }

    /// Whether a checkpoint is open. O(1).
    pub(crate) fn checkpoint_open(&self) -> bool {
        !self.checkpoints.is_empty()
    }

    /// Takes back each checkpoint still open where a statement fails (the
    /// top of this module).
    pub(crate) fn checkpoints_given_up(&mut self) {
        let Some(outermost) = self.checkpoints.first() else {
            return;
        };
        let checkpoint = Checkpoint {
            serial: outermost.serial,
            of: std::marker::PhantomData,
        };
        self.rollback(checkpoint);
    }

    /// Gives up what was done since a checkpoint, whatever ended it, a
    /// refusal included: the cells forced and the answers kept since are
    /// emptied, in O(1) each, every value made since is released and must
    /// not be used again, the facts about levels kept since are
    /// forgotten, the open entries made since are given up and those
    /// given a value since are open again, the binders the writer opened
    /// since are closed with no term and it stands where it stood, and
    /// the rest of the check is as it was. The steps spent stay spent.
    pub fn rollback(&mut self, checkpoint: Checkpoint<'s>) {
        self.rollback_as(checkpoint, Levels::Back);
    }

    /// Gives up what was done since a checkpoint as `rollback` does, the
    /// facts about levels kept since as `levels` says: they stay for a
    /// term read aside that stands in the block, whose levels are those
    /// its reading asked (`Check::shown`).
    pub(crate) fn rollback_as(&mut self, checkpoint: Checkpoint<'s>, levels: Levels) {
        for marks in self.ended(checkpoint) {
            self.rolled_back(marks, levels);
        }
    }

    fn rolled_back(&mut self, marks: Marks<'s>, levels: Levels) {
        let Marks {
            serial: _,
            below,
            memos,
            recursion,
            owing,
        } = marks;
        self.typing_memos.back(memos);
        self.recursion.back(recursion);
        self.owing.back(owing);
        self.below.checkpoint_back(below, levels);
    }

    /// Keeps what was done since a checkpoint.
    pub fn commit(&mut self, checkpoint: Checkpoint<'s>) {
        for marks in self.ended(checkpoint) {
            let Marks {
                serial: _,
                below,
                memos,
                recursion,
                owing,
            } = marks;
            self.below.checkpoint_kept(below);
            self.typing_memos.keep(memos);
            self.recursion.keep(recursion);
            self.owing.keep(owing);
        }
    }

    /// The `type` of the statement in work whose stated class is not
    /// asked yet. O(1).
    pub(crate) fn judging(&self) -> Option<luminus_terms::Member> {
        self.judging
    }

    /// Each `type` whose class and proposition are asked where the block
    /// ends, taken.
    pub(crate) fn take_formers_owed(&mut self) -> Vec<luminus_terms::Member> {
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
    pub(crate) fn take_declaration_refused(
        &mut self,
    ) -> Option<(Option<luminus_terms::Member>, Wrong)> {
        self.declaration_refused.take()
    }

    /// The statement in work ended: no `type` of the next waits to have
    /// its stated class asked. O(1).
    pub(crate) fn judging_ended(&mut self) {
        self.judging = None;
    }

    /// The member whose body the rules began first in the statement in
    /// work. O(1).
    pub(crate) fn first_body(&self) -> Option<luminus_terms::Member> {
        self.recursion.first_body
    }

    /// The statement in work ended: no body was begun in the next yet.
    pub(crate) fn take_first_body(&mut self) -> Option<luminus_terms::Member> {
        self.recursion.first_body.take()
    }

    /// The level of the sort of each binder of a type of a constructor a
    /// rule typed, by its term (`field_levels`). O(1) expected.
    pub(crate) fn field_levels_of(&self, term: Term) -> Vec<Found> {
        self.field_levels.get(&term).cloned().unwrap_or_default()
    }

    /// How many mentions of members of the block in work the values
    /// written back so far wrote (`quote.rs`): no rule wrote those, so
    /// whoever hands such a value to a rule has it read
    /// (`Check::written_back`). O(1).
    pub(crate) fn own_written(&self) -> u64 {
        self.recursion.own_written
    }

    /// An unknown that stands for a part whose walk waits: its walk gives
    /// the part before the block ends, or the block is refused. O(1).
    pub(crate) fn walk_waits_for(&mut self, unknown: luminus_terms::Unknown) {
        self.recursion.walks_waiting.push(unknown);
    }

    /// Keeps the members a provisional binding leans on (`memos.rs`).
    pub(crate) fn lean_binding(
        &mut self,
        local: crate::value::Local,
        members: &[luminus_work::entries::Leaned],
    ) {
        self.typing_memos.lean(local, members);
    }

    /// The members a provisional binding leans on, taken (`memos.rs`).
    pub(crate) fn take_leaned(
        &mut self,
        local: crate::value::Local,
    ) -> Option<Vec<luminus_work::entries::Leaned>> {
        self.typing_memos.take_leaned(local)
    }
}

impl<'s> std::ops::Deref for Typing<'s> {
    type Target = Counting<'s>;

    fn deref(&self) -> &Counting<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Typing<'s> {
    fn deref_mut(&mut self) -> &mut Counting<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Typing<'s> {
    fn work_layer(&mut self) -> &mut Work<'s> {
        self.below.work_layer()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.work_layer().walk_stack()
    }
}

impl<'s> luminus_conversion::layer::ConvertingLayer<'s> for Typing<'s> {
    fn converting(&mut self) -> &mut luminus_conversion::layer::Converting<'s> {
        self
    }
}

impl<'s> luminus_work::layer::Ends<'s> for Typing<'s> {
    type Beneath = Counting<'s>;

    /// Ends the check and gives back the layer of the count.
    fn into_beneath(self) -> Counting<'s> {
        self.below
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
    rules: Checkpoint<'s>,
    driver: M,
}

impl<'s, M> Open<'s, M> {
    fn opens<D: Driver<'s, Mark = M>>(driver: &mut D, kind: Kind) -> Self {
        driver.before_attempt();
        let check = driver.check();
        let opened = check.bracket_opens();
        let rules = check.checkpoint();
        if kind == Kind::Part {
            check.innermost_attempt_is_a_part();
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
                driver.check().commit(rules);
            }
            End::GiveUp(levels) => {
                driver.attempt_given_up(own);
                driver.check().rollback_as(rules, levels);
                driver.after_given_up();
            }
        }
        driver.check().bracket_closes(opened);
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
