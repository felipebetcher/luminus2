//! The layer of the readers and askers of the rules: the layer below it
//! (`luminus_checker_state`, `layer.rs`) and what only the askers and the layers above
//! read: the heads of the loops, the chain of goals the table of
//! instances gave, the hypotheses of the scope, and the bindings and
//! comparisons that wait for the end of the block.
//!
//! **An attempt.** `mark_own` names each field and how it comes back: a
//! table changed in place by its trail, a log by its length.
//! O(the fields) to mark and O(what changed) to take back.

use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_structures::Part;
use luminus_structures::{TrailMark, TrailedMap};

use crate::heads::Heads;
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::context::Context;
use luminus_checker_state::layer::{CheckerLayer, Reaches};
use luminus_checker_state::logs::Appended;

/// The readers and askers of the rules at work over one block.
// tidy(layer): the layer of the readers and askers of the rules, which reaches `Checker`
pub struct Asking<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(crate) below: Checker<'s>,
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
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
    /// The calls in work whose binders given last stand for variables
    /// (`luminus_checker_state`, `context.rs`).
    frames: Context<'s, AskingFrame>,
}

luminus_checker_state::layer!(Asking, below: Checker, []);

luminus_checker_state::frames! { pub AskingFrame;
    0 Call(GivenLast),
}

/// The variables that stand for the binders a call in work gives last,
/// each with its position, until the rule asks it again
/// (`luminus_checker_tokens`, `lib.rs`, `stands_for`). The search for tokens keeps the rest
/// of the call (`luminus_checker_tokens`, `lib.rs`, `CallInWork`), pushed and popped with
/// it.
#[derive(Default)]
pub(crate) struct GivenLast {
    standing: Vec<(usize, luminus_rules::Local)>,
}

/// A layer at or above the askers, which code of this layer is handed
/// where it runs code of a layer above.
/// Runs `walk` as a call in work, none of whose binders given last
/// stands for a variable yet; the call ends once `walk` answers, on every
/// path (`luminus_checker_state`, `context.rs`, `framed`).
pub fn call_in_work<'s, L: ReachesAsking<'s>, R>(
    check: &mut L,
    walk: impl FnOnce(&mut L) -> R,
) -> Result<R, luminus_rules::Wrong> {
    fn frames<'a, 's, L: ReachesAsking<'s>>(check: &'a mut L) -> &'a mut Context<'s, AskingFrame> {
        &mut check.asking().frames
    }
    let framed = luminus_checker_state::context::framed(
        check,
        frames::<L>,
        GivenLast::default(),
        |check, _| walk(check),
    )?;
    Ok(framed.1)
}

pub trait ReachesAsking<'s>: CheckerLayer<'s> {
    fn asking(&mut self) -> &mut Asking<'s>;
}

impl<'s, L: CheckerLayer<'s> + Reaches<Asking<'s>>> ReachesAsking<'s> for L {
    fn asking(&mut self) -> &mut Asking<'s> {
        self.reach()
    }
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

/// Where this layer stood as an attempt began, field by field
/// (`Asking::mark_own`).
pub struct Mark {
    frames: luminus_checker_state::context::Mark,
    heads: TrailMark,
    premises: TrailMark,
    logs: LogsMark,
}

impl<'s> Asking<'s> {
    pub fn new(below: Checker<'s>) -> Self {
        Self {
            below,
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
}

impl<'s> luminus_checker_state::layer::OwnFields<'s> for Asking<'s> {
    type OwnMark = Mark;
    type OwnAside = Option<Context<'s, AskingFrame>>;

    /// Marks every field of this layer as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Self::OwnMark {
        let Self {
            below: _,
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

    fn keep_own(&mut self, mark: Self::OwnMark) {
        self.frames.keep(mark.frames);
        self.heads.keep(mark.heads);
        self.premises.keep(mark.premises);
        self.logs.keep(mark.logs);
    }

    fn back_own(&mut self, mark: Self::OwnMark) {
        self.frames.back(mark.frames);
        self.heads.back(mark.heads);
        self.premises.back(mark.premises);
        self.logs.back(mark.logs);
    }

    fn set_aside_own(&mut self, parts: Parts) -> Option<Context<'s, AskingFrame>> {
        matches!(parts, Parts::Apart).then(|| std::mem::take(&mut self.frames))
    }

    fn bring_back_own(&mut self, frames: Option<Context<'s, AskingFrame>>) {
        if let Some(frames) = frames {
            self.frames = frames;
        }
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`CheckerLayer::start_statement`).
    fn statement_starts_own(&mut self) {
        self.frames = Context::default();
    }
}
