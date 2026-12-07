//! The check at the layer of work: the block in work and what every rule
//! shares, which each layer above holds beneath its own state
//! (`Converting`, `Counting`, `Typing`, `Writing`, `Check`). A layer
//! reaches the one below by dereference, so a rule of a layer calls the
//! rules beneath it as its own, and reads no field of a layer above.
//!
//! The layer is four parts: the writer of the block in work, the machine
//! of evaluation, the open entries and what it keeps beside them
//! (`kept.rs`). The rules above reach them through `HoldsWork`, each
//! apart or all at once (`Working`), and whoever drives the rules
//! through the few public methods of `Work` alone.
//!
//! What a checkpoint takes back of this layer: the attempts, the limits,
//! the machine's own marks and the open entries, and where the writer
//! stood (`CheckpointPart`).
//!
//! Time: a mark costs the depth of the machine's walk; a rollback O(1)
//! for each entry made or given since. Space: the state of the machine
//! and the region (`luminus_values`).

use luminus_structures::{Part, deeper};
use luminus_terms::{Depth, Site, Term, TermBuilder};

use crate::builder::Writer;
use crate::entries::{Entries, EntriesMark};
use crate::evaluate::{State, StateMark};
use crate::kept::{WorkKept, WorkKeptMark};
use crate::rules_in_force::InForceForBlock;
use crate::run::{Limits, Spot, Wrong};
use crate::value::{Environment, Region, Value};

/// The check at the layer of work: the block in work, the machine of
/// evaluation, the open entries and what the layer keeps beside them,
/// each a part of its own, lent apart by `HoldsWork`.
// tidy(layer): the lowest layer of the rules, the block in work
pub struct Work<'s> {
    /// The block in work: the writer of a block with unknowns.
    writer: Writer<'s>,
    /// The machine of evaluation and the region.
    machine: State<'s>,
    /// The open entries of the block in work (`entries.rs`).
    entries: Entries,
    /// The attempts, the limits and what else the layer keeps (`kept.rs`).
    kept: WorkKept<'s>,
}

/// The block in work with its open entries, one part: giving back an
/// entry takes its value back through the writer (`Entries::back`), and
/// only then does the writer stand where it stood and forget the members
/// reserved since that no rule declared. O(1) to mark and to keep; going
/// back O(the entries made or given since).
struct Block<'a, 's> {
    writer: &'a mut Writer<'s>,
    entries: &'a mut Entries,
}

/// Where the block in work stood at a mark.
struct BlockMark {
    stood: (Depth, Environment),
    /// The members of the block in work, declared or reserved.
    members: usize,
    entries: EntriesMark,
}

impl Part for Block<'_, '_> {
    type Mark = BlockMark;

    fn mark(&mut self) -> BlockMark {
        BlockMark {
            stood: (self.writer.depth(), self.writer.environment_now()),
            members: self.writer.builder.members_made(),
            entries: self.entries.mark(),
        }
    }

    fn keep(&mut self, mark: BlockMark) {
        self.entries.keep(mark.entries);
    }

    fn back(&mut self, mark: BlockMark) {
        let BlockMark {
            stood,
            members,
            entries,
        } = mark;
        self.writer.builder.forget_reserved_since(members);
        self.entries.back(entries, self.writer);
        self.writer.stand_back(stood.0, stood.1);
    }
}

/// What is taken back of the facts about levels where an attempt is
/// given up (`Typing::rollback`): every fact kept since, or none, for a
/// term read aside that stands in the block, whose levels are those its
/// reading asked (`Check::shown`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Levels {
    Back,
    Kept,
}

/// What a checkpoint holds of the layer of work (`CheckpointPart`).
pub struct WorkMark<'s> {
    kept: WorkKeptMark,
    block: BlockMark,
    state: StateMark<'s>,
}

/// The layer of work of a new block, that uses the memory of a region,
/// emptied first. A function, not a method of `Work`: whoever drives the
/// rules reaches `Work` but not this crate, so only the rules make one.
#[must_use]
pub fn new_work<'s>(region: Region, limits: Limits, in_force: InForceForBlock<'s>) -> Work<'s> {
    work_over(TermBuilder::new(), region, limits, in_force)
}

/// The layer of work over a block written by hand, as the rules' tests
/// write one.
#[must_use]
pub fn work_over<'s>(
    builder: TermBuilder<'s>,
    region: Region,
    limits: Limits,
    in_force: InForceForBlock<'s>,
) -> Work<'s> {
    Work {
        writer: Writer::over(builder),
        machine: State::new(region, limits.bounds()),
        entries: Entries::new(),
        kept: WorkKept::new(limits, in_force),
    }
}

impl<'s> Work<'s> {
    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(&mut self, term: Term, environment: Environment) -> Result<Value, Wrong> {
        self.working().evaluate(term, environment)
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub fn sites_made(&self) -> &[(Site, Spot)] {
        self.kept.sites_made()
    }

    /// The limits of the definition in work: each budget of the run, or
    /// `n` times each under `budget(n)`.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.kept.limits()
    }

    /// From here on, the check spends within `limits`, each budget whole
    /// again: whoever drives it calls this as each definition begins.
    pub fn within(&mut self, limits: Limits) {
        self.working().within(limits);
    }
}

/// The layer of work at work: each of its parts, lent apart, so that a
/// rule that reads two holds both, and the operations that read more
/// than one part. A view: made by `HoldsWork::working`, which the rules
/// above name and whoever drives them cannot, O(1), and never stored.
pub struct Working<'c, 's> {
    /// The writer of the block in work.
    pub writer: &'c mut Writer<'s>,
    /// The machine of evaluation and the region.
    pub machine: &'c mut State<'s>,
    /// The open entries of the block in work.
    pub entries: &'c mut Entries,
    /// What the layer keeps beside them.
    pub kept: &'c mut WorkKept<'s>,
}

impl<'s> Working<'_, 's> {
    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(&mut self, term: Term, environment: Environment) -> Result<Value, Wrong> {
        let root = self.machine.root();
        Ok(self
            .machine
            .evaluate(self.writer, root, term, environment)?)
    }

    /// From here on, the check spends within `limits`, each budget whole
    /// again, with the tuning it had.
    fn within(&mut self, limits: Limits) {
        self.kept.within(limits);
        self.machine.within(limits.bounds());
    }

    /// The innermost attempt open walks a part whose failure is said: its
    /// driver gives it up only where the walk said an error, which
    /// refuses the block (`WorkKept::innermost_attempt_is_a_part`). O(1).
    pub fn innermost_attempt_is_a_part(&mut self) {
        let members = self.writer.builder.members_made();
        self.kept.innermost_attempt_is_a_part(members);
    }
}

/// What the layer of work lends the layers of the rules above it and no
/// one else: each of its parts, read or written, and all of them apart
/// (`working`). It forwards no operation: an operation of the layer is a
/// method of the part it reads (`WorkKept`, `State`, `Writer`,
/// `Entries`) or, where it reads several, of the view (`Working`).
/// `luminus_rules` does not re-export this trait, so whoever drives the
/// rules, which depends on `luminus_rules` alone, cannot name it. Each
/// method is O(1).
pub trait HoldsWork<'s> {
    /// Its parts, lent apart.
    fn working(&mut self) -> Working<'_, 's>;
    /// The writer of the block in work, read.
    fn work(&self) -> &Writer<'s>;
    /// The writer of the block in work.
    fn work_mut(&mut self) -> &mut Writer<'s>;
    /// The machine of evaluation and the region, read.
    fn state(&self) -> &State<'s>;
    /// The machine of evaluation and the region.
    fn state_mut(&mut self) -> &mut State<'s>;
    /// The open entries of the block in work, read.
    fn entries(&self) -> &Entries;
    /// The open entries of the block in work.
    fn entries_mut(&mut self) -> &mut Entries;
    /// What the layer keeps beside them, read.
    fn work_kept(&self) -> &WorkKept<'s>;
    /// What the layer keeps beside them.
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s>;

    /// Asks the machine of evaluation with the block in work it reads,
    /// the two lent at once. O(1) beside what `ask` costs.
    fn evaluating<T>(&mut self, ask: impl FnOnce(&mut State<'s>, &Writer<'s>) -> T) -> T {
        let working = self.working();
        ask(working.machine, working.writer)
    }
}

impl<'s> HoldsWork<'s> for Work<'s> {
    #[inline]
    fn working(&mut self) -> Working<'_, 's> {
        Working {
            writer: &mut self.writer,
            machine: &mut self.machine,
            entries: &mut self.entries,
            kept: &mut self.kept,
        }
    }
    #[inline]
    fn work(&self) -> &Writer<'s> {
        &self.writer
    }
    #[inline]
    fn work_mut(&mut self) -> &mut Writer<'s> {
        &mut self.writer
    }
    #[inline]
    fn state(&self) -> &State<'s> {
        &self.machine
    }
    #[inline]
    fn state_mut(&mut self) -> &mut State<'s> {
        &mut self.machine
    }
    #[inline]
    fn entries(&self) -> &Entries {
        &self.entries
    }
    #[inline]
    fn entries_mut(&mut self) -> &mut Entries {
        &mut self.entries
    }
    #[inline]
    fn work_kept(&self) -> &WorkKept<'s> {
        &self.kept
    }
    #[inline]
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s> {
        &mut self.kept
    }
}

/// A check at some layer, or a view of one: what the walks of the rules
/// and of whoever drives them nest on (`Nesting`).
pub trait Layer<'s>: Sized {
    /// The budget of steps of the check, lent opaque (`Steps`). O(1).
    fn steps(&mut self) -> Steps<'_, 's>;

    /// The stack the walks of the check grow (`Limits::stack`). Whoever
    /// drives the rules runs a level of its own walk on it
    /// (`luminus_structures::deeper`), so one bound holds over both. O(1).
    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack;
}

/// The budget of steps of the check, lent so that a walk can be given a
/// budget whole and the check the steps it had left after
/// (`Nesting::steps_aside`). Opaque: only this crate reads it, so a layer
/// lends it and whoever drives the rules, which lends it on, can do
/// nothing else with it.
pub struct Steps<'a, 's>(&'a mut State<'s>);

/// The budget of steps of a machine, for a view of the rules that holds
/// the machine and not the layer (`Layer::steps`). O(1).
pub fn steps_of<'a, 's>(machine: &'a mut State<'s>) -> Steps<'a, 's> {
    Steps(machine)
}

impl<'s> Layer<'s> for Work<'s> {
    fn steps(&mut self) -> Steps<'_, 's> {
        Steps(&mut self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

/// The mark a layer of the check holds: its own parts with the mark of
/// the layer beneath, made as an attempt opens and taken back or kept as
/// it ends (`Typing::mark_whole`, which marks `Work`, `Converting` and
/// `Counting`). Each layer says its mark through this one trait, so no
/// method of a layer is taken for another's of the same name. It is not
/// `Part`, which a driver can name: `luminus_rules` does not re-export
/// it, so whoever drives the rules marks the check only through the
/// rules' brackets. O(the fields of the layers) to mark, and O(what
/// changed) to take back or keep.
pub trait CheckpointPart<'s> {
    /// Where the layer and those beneath stood as the checkpoint was made.
    type Mark;

    fn checkpoint_mark(&mut self) -> Self::Mark;

    /// Takes back what changed since the mark; the facts about levels
    /// kept since stay where `levels` says.
    fn checkpoint_back(&mut self, mark: Self::Mark, levels: Levels);

    /// Keeps what changed since the mark.
    fn checkpoint_kept(&mut self, mark: Self::Mark);
}

/// A layer of the check once its check ended: it gives back what is
/// beneath it, the layer below, and at the bottom the writer of the
/// block and its region (`Check::finish`). Not re-exported by the
/// rules, as `CheckpointPart`. O(1).
pub trait Ends<'s> {
    type Beneath;

    fn into_beneath(self) -> Self::Beneath;
}

/// What any layer runs on the layer of work beneath it, with code of its
/// own layer.
pub trait Nesting<'s>: Layer<'s> {
    /// One level of a walk of the rules that nests once for each level
    /// of what it reads. It runs on a stack that grows, so its depth is
    /// bounded by `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |check| check.walk_stack(), inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::run::Budget::Stack).into()))
    }

    /// Runs `aside` with a budget of steps of its own, whole, and gives
    /// the check back the steps it had left: what `aside` spends is
    /// spent by no answer. For what is made of an answer and read by no
    /// rule, the term of a message (`quote_settled`), so that the text
    /// does not hang on what was spent before it, and the work after it
    /// on what it spent.
    fn steps_aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, StepsWhole, aside)
    }
}

/// A budget of steps whole for the extent of a walk (`luminus_structures`,
/// `setting.rs`): the steps the check had left are put back after.
struct StepsWhole;

impl<'s, L: Layer<'s>> luminus_structures::setting::Setting<L> for StepsWhole {
    /// The steps left before.
    type Before = u64;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> u64 {
        check.steps().0.steps_whole()
    }

    fn put_back(left: u64, check: &mut L, _: luminus_structures::setting::Bracket) {
        check.steps().0.steps_back(left);
    }
}

impl<'s, L: Layer<'s>> Nesting<'s> for L {}

impl<'s> Working<'_, 's> {
    /// The block in work with its open entries, as one part.
    fn block(&mut self) -> Block<'_, 's> {
        Block {
            writer: self.writer,
            entries: self.entries,
        }
    }
}

/// The parts of the layer of work mark themselves, so that whoever holds
/// them lent apart (a view of a layer above) marks them as the layer
/// would.
impl<'s> crate::layer::CheckpointPart<'s> for Working<'_, 's> {
    type Mark = WorkMark<'s>;

    /// Marks this layer, to come back to with `back`. Every field is
    /// named here, so one added does not compile until it says how it
    /// comes back. O(the depth of the machine's walk).
    fn checkpoint_mark(&mut self) -> WorkMark<'s> {
        let block = self.block().mark();
        let Self {
            // Marked as one part (`Block`).
            writer: _,
            entries: _,
            machine,
            kept,
        } = self;
        WorkMark {
            kept: kept.mark(),
            block,
            state: machine.mark(),
        }
    }

    /// Gives up what this layer did since a mark: the attempt, the
    /// limits, the machine, the entries made or given since, the members
    /// reserved since that no rule declared, and where the writer stood.
    fn checkpoint_back(&mut self, mark: WorkMark<'s>, _: Levels) {
        let WorkMark { kept, block, state } = mark;
        self.kept.back(kept);
        self.machine.back(state);
        self.block().back(block);
    }

    /// Keeps what this layer did since a mark. The region's own mark is
    /// the layer of conversion's, which keeps it.
    fn checkpoint_kept(&mut self, mark: WorkMark<'s>) {
        let WorkMark { kept, block, state } = mark;
        self.kept.keep(kept);
        self.machine.keep(state);
        self.block().keep(block);
    }
}

impl<'s> crate::layer::CheckpointPart<'s> for Work<'s> {
    type Mark = WorkMark<'s>;

    fn checkpoint_mark(&mut self) -> WorkMark<'s> {
        self.working().checkpoint_mark()
    }

    fn checkpoint_back(&mut self, mark: WorkMark<'s>, levels: Levels) {
        self.working().checkpoint_back(mark, levels);
    }

    fn checkpoint_kept(&mut self, mark: WorkMark<'s>) {
        self.working().checkpoint_kept(mark);
    }
}

impl<'s> crate::layer::Ends<'s> for Work<'s> {
    type Beneath = (Writer<'s>, Region);

    /// Ends the check and gives back the block in work and the region,
    /// for the next check.
    fn into_beneath(self) -> (Writer<'s>, Region) {
        (self.writer, self.machine.into_region())
    }
}
