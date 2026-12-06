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
//! Time: a checkpoint costs the depth of the walk and the region's
//! checkpoint, a rollback O(1) for each cell, answer and value made
//! since, and a commit O(1). Space: what the layers keep.

use luminus_structures::Map;
use luminus_terms::Term;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::CheckpointPart;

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
    pub(crate) owing: Owing,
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
    pub(crate) declaration_refused: Option<(Option<luminus_terms::Member>, Wrong)>,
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
        for marks in self.ended(checkpoint) {
            self.rolled_back(marks, false);
        }
    }

    /// Gives up what was done since a checkpoint as `rollback` does, but
    /// for the facts about levels kept since, which stay: for a term read
    /// aside that stands in the block, whose levels are those its reading
    /// asked (`Check::shown`).
    pub(crate) fn rollback_keeping_levels(&mut self, checkpoint: Checkpoint<'s>) {
        for marks in self.ended(checkpoint) {
            self.rolled_back(marks, true);
        }
    }

    fn rolled_back(&mut self, marks: Marks<'s>, keep_levels: bool) {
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
        self.below.checkpoint_back(below, keep_levels);
        if self.attempts() == 0 {
            self.owing.settled();
        }
    }

    /// Keeps what was done since a checkpoint.
    pub fn commit(&mut self, checkpoint: Checkpoint<'s>) {
        for marks in self.ended(checkpoint) {
            let Marks {
                serial: _,
                below,
                memos,
                // What is found of the bodies and owed since stays.
                recursion: _,
                owing: _,
            } = marks;
            self.below.checkpoint_kept(below);
            self.typing_memos.commit(memos);
            if self.attempts() == 0 {
                self.owing.settled();
            }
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
