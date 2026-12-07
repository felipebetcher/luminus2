//! The check at the layer of typing: the layer of the count beneath, and
//! what the rules of typing keep: what each binding holds that may not
//! end and what it leans on, the bodies in work with the mentions
//! termination logs, the comparisons owed, the levels of the fields of
//! a constructor typed, and whether the driver of a finished term reads
//! a term written back. The mark of the whole check is made here: the
//! layers above keep nothing an attempt takes back.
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
use luminus_count::log::Opened;
use luminus_count::rules_only::LogForRules;
use luminus_structures::Map;
use luminus_structures::Part;
use luminus_terms::Term;
use luminus_work::layer::CheckpointPart;
use luminus_work::layer::HoldsWork;
pub use luminus_work::layer::Levels;

use crate::kernel::memos::{TypingMemos, TypingMemosMark};
use crate::kernel::steps::owed::{Owing, OwingMark};
use crate::kernel::termination::recursion::{Recursion, RecursionMark};
use luminus_conversion::level::Found;
use luminus_count::layer::{CountLayer, CountingMark, HoldsCounting};
use luminus_work::layer::Layer;
use luminus_work::run::{Refusal, Wrong};

/// The check at the layer of typing.
// tidy(layer): the fourth layer of the rules, which reaches `Counting`
pub struct Typing<'s> {
    below: CountLayer<'s>,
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
}

/// Where the check stood as an attempt opened: the marks of every layer.
/// The brackets of this module mark the check and end each mark on its
/// frame (`attempt`, `attempts`); the one other is the mark the end of a
/// block keeps and ends where the block is frozen (`TypingForRules::mark_whole`,
/// `luminus_rules`, `Judged`). No driver can name one.
#[must_use]
pub struct Stood<'s> {
    below: CountingMark<'s>,
    memos: TypingMemosMark,
    recursion: RecursionMark,
    owing: OwingMark,
}

impl<'s> Typing<'s> {
    pub(crate) fn new(below: CountLayer<'s>) -> Self {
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
        }
    }

    /// Marks the state of the check, to come back to with `back_to`.
    /// Marks nest: the last one made is the first one ended. Each layer
    /// names every field of its own in its mark, so one added does not
    /// compile until it says how it comes back. O(the depth of the walk),
    /// and what the region's mark costs.
    pub(crate) fn mark_whole(&mut self) -> Stood<'s> {
        let below = self.below.checkpoint_mark();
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
        } = self;
        Stood {
            below,
            memos: typing_memos.mark(),
            recursion: recursion.mark(),
            owing: owing.mark(),
        }
    }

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
    pub(crate) fn back_to(&mut self, stood: Stood<'s>, levels: Levels) {
        let Stood {
            below,
            memos,
            recursion,
            owing,
        } = stood;
        self.typing_memos.back(memos);
        self.recursion.back(recursion);
        self.owing.back(owing);
        self.below.checkpoint_back(below, levels);
    }

    /// Keeps what was done since a mark.
    fn keep_since(&mut self, stood: Stood<'s>) {
        let Stood {
            below,
            memos,
            recursion,
            owing,
        } = stood;
        self.below.checkpoint_kept(below);
        self.typing_memos.keep(memos);
        self.recursion.keep(recursion);
        self.owing.keep(owing);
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
    type Target = CountLayer<'s>;

    fn deref(&self) -> &CountLayer<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Typing<'s> {
    fn deref_mut(&mut self) -> &mut CountLayer<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Typing<'s> {
    fn steps(&mut self) -> luminus_work::layer::Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> luminus_conversion::layer::HoldsConverting<'s> for Typing<'s> {
    #[inline]
    fn converting(&mut self) -> luminus_conversion::layer::Converting<'_, 's> {
        self.below.converting()
    }
}

impl<'s> luminus_count::layer::HoldsCounting<'s> for Typing<'s> {
    #[inline]
    fn counting(&mut self) -> luminus_count::layer::Counting<'_, 's> {
        self.below.counting()
    }
}

impl luminus_count::layer::ReadsCountKept for Typing<'_> {
    #[inline]
    fn count_kept(&self) -> &luminus_count::log::CountKept {
        self.below.count_kept()
    }
}

impl luminus_count::layer::HoldsCountKept for Typing<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut luminus_count::log::CountKept {
        self.below.count_kept_mut()
    }
}

impl<'s> luminus_work::layer::Ends<'s> for Typing<'s> {
    type Beneath = CountLayer<'s>;

    /// Ends the check and gives back the layer of the count.
    fn into_beneath(self) -> CountLayer<'s> {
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
    rules: Stood<'s>,
    driver: M,
}

impl<'s, M> Open<'s, M> {
    fn opens<D: Driver<'s, Mark = M>>(driver: &mut D, kind: Kind) -> Self {
        driver.before_attempt();
        let check = driver.check();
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
                driver.check().keep_since(rules);
            }
            End::GiveUp(levels) => {
                driver.attempt_given_up(own);
                driver.check().back_to(rules, levels);
                driver.after_given_up();
            }
        }
        driver.check().counting().bracket_closes(opened);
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
