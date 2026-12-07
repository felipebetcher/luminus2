//! What the readers and askers of the rules keep over the block
//! (`AskingKept`): the heads of the loops, the chain of goals the table of
//! instances gave, the hypotheses of the scope, the bindings and
//! comparisons that wait for the end of the block, and the calls in work.
//! And the view a function of this crate is given (`Asking`): the
//! checker, and this part, one `&mut` each, which whoever holds them
//! lends (`HoldsAsking`).
//!
//! **An attempt.** `AskingKept::mark` names each field and how it comes
//! back: a table changed in place by its trail, a log by its length.
//! O(the fields) to mark and O(what changed) to take back. The view marks
//! this part with the checker (`Driver`).

use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_structures::Part;
use luminus_structures::{TrailMark, TrailedMap};

use crate::heads::Heads;
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::context::Context;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::logs::Appended;

/// What the readers and askers of the rules keep over one block.
pub struct AskingKept<'s> {
    /// The heads of the loops, in work or decided (`heads.rs`).
    // tidy(table): no answer: the heads of the loops of the definition in work, each changed in
    // place as its calls are walked; an attempt given up takes back what it changed
    pub(crate) heads: Heads<'s>,
    /// Each premise of an instance the table gave, an unknown, with the
    /// unknown the instance was given to and the slot and the type of
    /// that one's goal: the chain of goals (`instances.rs`, `from_table`).
    // tidy(table): no answer: the chain of goals the table of instances gave, by the unknown of
    // each premise, which a goal that repeats an ancestor reads (`instances.rs`, `from_table`); an
    // attempt given up takes back what it entered
    pub(crate) premises: TrailedMap<Unknown, (Unknown, luminus_names::names::Slot, Value)>,
    /// What this part appends over the block.
    pub(crate) logs: Logs,
    /// The calls in work whose binders given last stand for variables
    /// (`luminus_checker_state`, `context.rs`).
    frames: Context<'s, AskingFrame>,
}

/// What a function of the askers is given: the checker, and what the
/// askers keep.
pub struct Asking<'c, 's> {
    pub checker: &'c mut Checker<'s>,
    pub asking: &'c mut AskingKept<'s>,
}

luminus_checker_state::frames! { pub AskingFrame;
    0 Call(GivenLast),
}

/// The variables that stand for the binders a call in work gives last,
/// each with its position, until the rule asks it again
/// (`luminus_checker_tokens`, `call.rs`, `stands_for`). The search for tokens keeps the rest
/// of the call (`luminus_checker_tokens`, `call.rs`, `CallInWork`), pushed and popped with
/// it.
#[derive(Default)]
pub(crate) struct GivenLast {
    standing: Vec<(usize, luminus_rules::Local)>,
}

/// Runs `walk` as a call in work, none of whose binders given last
/// stands for a variable yet; the call ends once `walk` answers, on every
/// path (`luminus_checker_state`, `context.rs`, `framed`).
pub fn call_in_work<'s, L: HoldsAsking<'s>, R>(
    check: &mut L,
    walk: impl FnOnce(&mut L) -> R,
) -> Result<R, luminus_rules::Wrong> {
    fn frames<'a, 's, L: HoldsAsking<'s>>(check: &'a mut L) -> &'a mut Context<'s, AskingFrame> {
        &mut check.asking().asking.frames
    }
    let framed = luminus_checker_state::context::framed(
        check,
        frames::<L>,
        GivenLast::default(),
        |check, _| walk(check),
    )?;
    Ok(framed.1)
}

/// Whoever holds what the askers read, which code of this crate is
/// handed where it runs code of a crate above: it lends the view.
pub trait HoldsAsking<'s>: HoldsChecker<'s> {
    fn asking(&mut self) -> Asking<'_, 's>;
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// The bindings whose values wait for the end of the block, which
    /// decides the members their calls lean on (`in_front::decided_late`).
    late: Appended<luminus_rules::Late>,
    /// The comparisons that wait on one of those values at the end of
    /// their statement, asked again when the block ends.
    late_comparisons: Appended<luminus_checker_state::checker::LateComparison>,
    /// The hypotheses of the scope, by the head of their type
    /// (`unify.rs`, `Hypotheses`).
    hypotheses: crate::unify::Hypotheses,
}

/// The calls in work, set aside where the walk goes elsewhere with its
/// parts `Apart` (`AskingKept::set_aside`).
pub type Aside<'s> = Option<Context<'s, AskingFrame>>;

/// Where this part stood as an attempt began, field by field
/// (`AskingKept::mark`).
pub struct Mark {
    frames: luminus_checker_state::context::Mark,
    heads: TrailMark,
    premises: TrailMark,
    logs: LogsMark,
}

impl<'s> AskingKept<'s> {
    pub fn new() -> Self {
        Self {
            heads: Heads::default(),
            premises: TrailedMap::default(),
            logs: Logs::default(),
            frames: Context::default(),
        }
    }

    /// The heads of the loops in work (`heads.rs`).
    pub fn heads(&self) -> &Heads<'s> {
        &self.heads
    }

    /// A loop's head in work; its number.
    pub fn push_head(&mut self, head: crate::heads::Head<'s>) -> usize {
        self.heads.push(head);
        self.heads.len() - 1
    }

    /// Changes a head in place by `change`, which answers what undoes it.
    pub fn change_head<R>(
        &mut self,
        head: usize,
        change: impl FnOnce(&mut crate::heads::Head<'s>) -> (R, crate::heads::Change),
    ) -> R {
        self.heads.change(head, change)
    }

    /// A binding whose value waits for the end of the block
    /// (`luminus_checker_tokens`, `in_front::decided_late`).
    pub fn decided_late(&mut self, late: luminus_rules::Late) {
        self.logs.late.push(late);
    }

    /// Whether the value of a binding the end of the block decides is the
    /// unknown `on`.
    pub fn is_late(&self, on: Unknown) -> bool {
        self.logs.late.iter().any(|late| late.unknown() == on)
    }

    /// A comparison that waits on the value of a binding the end of the
    /// block decides, asked again when the block ends.
    pub fn compared_late(&mut self, comparison: luminus_checker_state::checker::LateComparison) {
        self.logs.late_comparisons.push(comparison);
    }

    /// A variable stands for the binder at `position` of the call in work,
    /// until the rule asks it again.
    pub fn stands_for(&mut self, position: usize, variable: luminus_rules::Local) {
        self.frames.change_last::<GivenLast, ()>(|call| {
            call.standing.push((position, variable));
            (
                (),
                Box::new(|call| {
                    call.standing.pop();
                }),
            )
        });
    }

    /// The variables that stand for binders the innermost call in work
    /// gives last, with their positions.
    pub fn innermost_given_last(&self) -> &[(usize, luminus_rules::Local)] {
        self.frames
            .last::<GivenLast>()
            .map_or(&[], |call| &call.standing)
    }

    /// The variables that stand for binders the calls in work give last,
    /// innermost first. O(the calls and what they give last).
    pub(crate) fn given_last_standing(&self) -> impl Iterator<Item = luminus_rules::Local> + '_ {
        self.frames
            .iter::<GivenLast>()
            .flat_map(|(_, call)| call.standing.iter().map(|&(_, variable)| variable))
    }

    /// Sets aside the calls in work where the walk goes elsewhere with
    /// its parts `Apart`.
    pub fn set_aside(&mut self, parts: Parts) -> Aside<'s> {
        matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames))
    }

    /// Brings back what `set_aside` set aside.
    pub fn bring_back(&mut self, frames: Aside<'s>) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
    }

    /// Starts a statement with no call in work.
    pub fn statement_starts(&mut self) {
        self.frames = Context::default();
    }
}

impl Default for AskingKept<'_> {
    fn default() -> Self {
        Self::new()
    }
}

/// Every field is named in `mark`, with how it comes back.
impl<'s> Part for AskingKept<'s> {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            heads,
            premises,
            logs,
            frames,
        } = self;
        Mark {
            frames: frames.mark(),
            heads: heads.mark(),
            premises: premises.mark(),
            logs: logs.mark(),
        }
    }

    fn keep(&mut self, mark: Mark) {
        self.frames.keep(mark.frames);
        self.heads.keep(mark.heads);
        self.premises.keep(mark.premises);
        self.logs.keep(mark.logs);
    }

    fn back(&mut self, mark: Mark) {
        self.frames.back(mark.frames);
        self.heads.back(mark.heads);
        self.premises.back(mark.premises);
        self.logs.back(mark.logs);
    }
}

/// The view lends itself again, for as long as it is borrowed.
impl<'s> HoldsAsking<'s> for Asking<'_, 's> {
    fn asking(&mut self) -> Asking<'_, 's> {
        Asking {
            checker: self.checker,
            asking: self.asking,
        }
    }
}

/// An attempt over the view marks what the askers keep with the checker,
/// and ends them in the same order.
impl<'s> luminus_rules::Driver<'s> for Asking<'_, 's> {
    type Mark = (Mark, <Checker<'s> as luminus_rules::Driver<'s>>::Mark);

    fn before_attempt(&mut self) {
        self.checker.before_attempt();
    }

    fn attempt_marks(&mut self) -> Self::Mark {
        (self.asking.mark(), self.checker.attempt_marks())
    }

    fn attempt_ends(&mut self) {
        self.checker.attempt_ends();
    }

    fn attempt_kept(&mut self, (asking, checker): Self::Mark) {
        self.asking.keep(asking);
        self.checker.attempt_kept(checker);
    }

    fn attempt_given_up(&mut self, (asking, checker): Self::Mark) {
        self.asking.back(asking);
        self.checker.attempt_given_up(checker);
    }

    fn after_given_up(&mut self) {
        self.checker.after_given_up();
    }
}

/// The view lends the rules' stack of the check.
impl<'s> luminus_rules::Layer<'s> for Asking<'_, 's> {
    fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
        luminus_rules::Layer::steps(&mut self.checker.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.checker.rules)
    }
}

/// The view lends the view of typing of the check.
impl<'s> luminus_rules::HoldsTyping<'s> for Asking<'_, 's> {
    #[inline]
    fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
        self.checker.rules.typing()
    }
}

impl<'s> HoldsChecker<'s> for Asking<'_, 's> {
    fn checker(&mut self) -> &mut Checker<'s> {
        self.checker
    }

    type Aside = Aside<'s>;

    fn set_aside(&mut self, parts: Parts) -> Self::Aside {
        self.asking.set_aside(parts)
    }

    fn bring_back(&mut self, aside: Self::Aside) {
        self.asking.bring_back(aside);
    }
}
