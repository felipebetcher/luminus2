//! What termination keeps while a block is typed (`Recursion`): the
//! mentions of a definition of a cycle not whole yet, each with what its
//! arguments are of the parameters, the bodies in work, and what a
//! member's check takes of them when it ends (`take_mentions`,
//! `take_logged_of`).
//!
//! Time: O(1) to log a mention; O(the mentions logged) to take them.
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

use crate::kernel::layer::Typing;
use crate::kernel::termination::arguments::Passed;
use crate::kernel::termination::bodies::BodyBegun;
use crate::kernel::termination::bodies::Caller;
use crate::kernel::termination::bodies::LabelEntry;
use crate::value::{Local, Value};
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::KnownForRules;
use luminus_count::CountReads;
use luminus_count::layer::HoldsCounting;
use luminus_structures::Part;
use luminus_terms::Member;
use luminus_work::run::Spot;
use luminus_work::run::{Refusal, Wrong};

/// A mention, in the body of `caller`, of a definition of the block in
/// work whose cycle was not whole there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CycleMention {
    pub caller: Member,
    pub callee: Member,
    pub place: Spot,
    /// Where the mention is the function of a call: what each argument
    /// is, read when the mentions are taken.
    pub call: Option<Box<[Passed]>>,
    /// Where the call is compiled: each instance binder of the caller
    /// that the argument of an instance binder of the callee names
    /// (`copies.rs`, `Cycles`).
    pub handed: Box<[Handed]>,
}

/// What the body of one member logged of its cycle (`take_logged_of`).
pub struct Logged {
    pub mentions: Vec<CycleMention>,
    pub not_ending: Vec<(Member, luminus_terms::Holds)>,
    pub asked: Vec<crate::kernel::termination::holds::HoldsQuestion>,
}

/// An instance binder of the caller, by its position, named in the
/// argument of the callee's instance binder at `to`: the argument is
/// that binder itself, or grows from it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Handed {
    pub from: u32,
    pub to: u32,
    pub grows: bool,
}

/// What an argument of a call is: read where the call stands, or, for
/// an unknown that the end of its statement fills, read then.
#[derive(Clone, Copy, Debug)]
pub(super) enum Argument {
    Read(Passed),
    Later(Value),
}

/// A mention that is the function of a call: the mention, where the
/// parameters it is read against are in `Recursion::parameters`, the
/// arguments, and where the call is compiled each argument of an
/// instance binder of the callee, by its position.
type MentionCall = (usize, usize, Box<[Argument]>, Instances);

/// The argument of each instance binder of a callee, by its position.
pub(crate) type Instances = Box<[(u32, Value)]>;

/// The arguments of a call of a label, in the order of its parameters.
pub(super) type LabelCall = Box<[Value]>;

pub(crate) struct Recursion {
    pub(super) callers: Vec<Caller>,
    /// How many bodies were begun: the serial of the next.
    pub(super) begun: u64,
    /// Each body begun since the mentions were last taken, by its serial
    /// less `bodies_from`, for a walk taken up to stand in again.
    pub(super) begun_bodies: Vec<BodyBegun>,
    pub(super) bodies_from: u64,
    /// Each entry of a label begun since the mentions were last taken,
    /// by its serial: the label, and the entry it was begun inside.
    pub(super) begun_labels: Vec<(Local, Option<u32>)>,
    /// The binders of each body begun since the mentions were last
    /// taken, which what an argument is is read against.
    pub(super) parameters: Vec<Vec<Local>>,
    pub(super) mentions: Vec<CycleMention>,
    pub(super) calls: Vec<MentionCall>,
    /// The mention typed last, which the call typed next may be of.
    pub(super) callee: Option<usize>,
    /// Each place a body holds what may not end, with its definition
    /// (`holds.rs`), once for each such part.
    pub(super) not_ending: Vec<(Member, luminus_terms::Holds)>,
    /// What a body held of a definition whose places were not stated
    /// yet, for the run that writes the block to answer (`holds.rs`).
    pub(super) asked: Vec<crate::kernel::termination::holds::HoldsQuestion>,
    /// What the branches of the `match`es in work hold that may not end,
    /// innermost last: the value of a `match` holds what each holds.
    pub(crate) branch_held: Vec<crate::kernel::termination::holds::Holding>,
    /// What parts walked later will hold, taken before the walks gave
    /// them (`holds.rs`, `Pending`).
    pub(super) pending_taken: Vec<crate::kernel::termination::holds::PendingTaken>,
    /// What each part a walk taken up later gave holds, by the unknown
    /// that stood for it: a holding of that unknown taken later is taken
    /// at once.
    pub(super) walks_gave: Vec<(
        luminus_terms::Unknown,
        Option<Box<crate::kernel::termination::holds::Holding>>,
    )>,
    /// Each unknown that stands for a part whose walk waits
    /// (`Check::walk_waits`), in the order made: its walk gives the part
    /// before the block ends (`walks_gave`), or the block is refused,
    /// since what the part holds was taken as pending.
    pub(in crate::kernel) walks_waiting: Vec<luminus_terms::Unknown>,
    /// Each label whose entry is walked, innermost last.
    pub(super) labels: Vec<LabelEntry>,
    /// How many mentions of members of the block in work a value
    /// written back wrote (`quote.rs`): no rule wrote those, so whoever
    /// hands such a value to a rule has it read (`Check::written_back`).
    pub(in crate::kernel) own_written: u64,
    /// Each parameter of a label or of a join point, with what each call
    /// of it gave it: what it is of the binders of a body is the least of
    /// those.
    pub(super) stands_for: Vec<(Local, Vec<Value>)>,
    /// Each join point whose function was walked, with its binders: a
    /// call of it after gives each binder a value it stands for.
    pub(super) joins_walked: Vec<(Local, Vec<Local>)>,
    /// The member whose body the rules began first in the statement in
    /// work (`body_begins`): the end of the statement reads it, and no
    /// attempt takes it back.
    pub(in crate::kernel) first_body: Option<Member>,
    /// The callee of each erased call that was an unknown where the call
    /// ended (`call.rs`, `Callee::ErasedUnknown`), which `held` may fill:
    /// asked where the open entries of the statement are filled
    /// (`take_mentions`).
    pub(crate) held_owed: Vec<Value>,
}

/// What `Recursion::mark` keeps, to come back to.
pub(crate) struct RecursionMark {
    callers: Vec<Caller>,
    parameters: Vec<Vec<Local>>,
    mentions: usize,
    calls: usize,
    callee: Option<usize>,
    not_ending: usize,
    asked: usize,
    branch_held: Vec<crate::kernel::termination::holds::Holding>,
    pending_taken: Vec<crate::kernel::termination::holds::PendingTaken>,
    walks_gave: usize,
    walks_waiting: usize,
    labels: Vec<LabelEntry>,
    own_written: u64,
    stands_for: Vec<(Local, Vec<Value>)>,
    joins_walked: Vec<(Local, Vec<Local>)>,
    held_owed: usize,
}

impl Default for Recursion {
    fn default() -> Self {
        Self::new()
    }
}

impl Recursion {
    pub(in crate::kernel) fn new() -> Self {
        Self {
            callers: Vec::new(),
            begun: 0,
            begun_bodies: Vec::new(),
            bodies_from: 0,
            begun_labels: Vec::new(),
            parameters: Vec::new(),
            mentions: Vec::new(),
            calls: Vec::new(),
            callee: None,
            not_ending: Vec::new(),
            asked: Vec::new(),
            branch_held: Vec::new(),
            pending_taken: Vec::new(),
            walks_gave: Vec::new(),
            walks_waiting: Vec::new(),
            labels: Vec::new(),
            own_written: 0,
            stands_for: Vec::new(),
            joins_walked: Vec::new(),
            first_body: None,
            held_owed: Vec::new(),
        }
    }
}

/// What is logged comes back by its length, and the rest by a copy.
impl Part for Recursion {
    type Mark = RecursionMark;

    fn mark(&mut self) -> RecursionMark {
        let Self {
            callers,
            // A body or an entry begun is told by its serial, which an
            // attempt given up does not take back.
            begun: _,
            begun_bodies: _,
            bodies_from: _,
            begun_labels: _,
            parameters,
            mentions,
            calls,
            callee,
            not_ending,
            asked,
            branch_held,
            pending_taken,
            walks_gave,
            walks_waiting,
            labels,
            own_written,
            stands_for,
            joins_walked,
            // Read where the statement ends, which no attempt cuts.
            first_body: _,
            held_owed,
        } = self;
        RecursionMark {
            callers: callers.clone(),
            parameters: parameters.clone(),
            mentions: mentions.len(),
            calls: calls.len(),
            callee: *callee,
            not_ending: not_ending.len(),
            asked: asked.len(),
            branch_held: branch_held.clone(),
            pending_taken: pending_taken.clone(),
            walks_gave: walks_gave.len(),
            walks_waiting: walks_waiting.len(),
            labels: labels.clone(),
            own_written: *own_written,
            stands_for: stands_for.clone(),
            joins_walked: joins_walked.clone(),
            held_owed: held_owed.len(),
        }
    }

    fn keep(&mut self, _: RecursionMark) {}

    fn back(&mut self, mark: RecursionMark) {
        let RecursionMark {
            callers,
            parameters,
            mentions,
            calls,
            callee,
            not_ending,
            asked,
            branch_held,
            pending_taken,
            walks_gave,
            walks_waiting,
            labels,
            own_written,
            stands_for,
            joins_walked,
            held_owed,
        } = mark;
        self.callers = callers;
        self.parameters = parameters;
        self.mentions.truncate(mentions);
        self.calls.truncate(calls);
        self.callee = callee;
        self.not_ending.truncate(not_ending);
        self.asked.truncate(asked);
        self.branch_held = branch_held;
        self.pending_taken = pending_taken;
        self.walks_gave.truncate(walks_gave);
        self.walks_waiting.truncate(walks_waiting);
        self.labels = labels;
        self.own_written = own_written;
        self.stands_for = stands_for;
        self.joins_walked = joins_walked;
        self.held_owed.truncate(held_owed);
    }
}

impl<'s> Typing<'_, 's> {
    /// Each instance binder among `parameters` that the argument of an
    /// instance binder names, read when the mentions are taken: the
    /// argument is that binder itself, a binding opening to its value, or
    /// a piece of it, which do not grow; or it grows from it
    /// (`language/values.md`, Keys). O(each argument).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), so no unknown is left to wait on
    fn handed(
        &mut self,
        instances: &[(u32, Value)],
        parameters: &[Local],
    ) -> Result<Box<[Handed]>, Wrong> {
        let mut handed = Vec::new();
        for &(to, value) in instances {
            // A piece of a binder is smaller than it: a cycle that hands
            // pieces on makes as many copies as the value has levels.
            if let Passed::Piece(from) = self.passed(value, parameters)?
                && self.is_constant(parameters[from as usize])
            {
                handed.push(Handed {
                    from,
                    to,
                    grows: false,
                });
                continue;
            }
            let mut itself = self.machine.force(self.writer, value)?;
            while let Some(local) = itself.as_it_stands().local()
                && let Some(bound) = self.machine.opened_local(local)
            {
                itself = self.machine.force(self.writer, bound)?;
            }
            for local in self.counting().locals_named(value)? {
                let Some(from) = parameters.iter().position(|parameter| *parameter == local) else {
                    continue;
                };
                if !self.is_constant(local) {
                    continue;
                }
                handed.push(Handed {
                    from: from as u32,
                    to,
                    grows: !matches!(itself.as_it_stands().local(), Some(named) if named == local),
                });
            }
        }
        Ok(handed.into())
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait RecursionForRules<'s> {
    /// The mentions logged since they were last taken, in the order
    /// typed. No body is in work after.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong>;

    /// What the body of one member logged of its cycle since the
    /// mentions were last taken: its mentions, with what each argument of
    /// a call is, the places it holds what may not end, and what it held
    /// of definitions whose places were not stated yet. The rest stays
    /// for the end of the statement. Asked only where every entry is
    /// found and no attempt is open, so an argument is read as the end
    /// of the statement would read it, and no mark of an attempt counts
    /// what is taken. O(the mentions and the places logged).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn take_logged_of(&mut self, member: Member) -> Result<Logged, Wrong>;

    /// The places the bodies held what may not end, each with its
    /// definition, since they were last taken.
    fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)>;

    /// What the bodies held of definitions whose places were not stated
    /// yet, since they were last taken.
    fn take_asked(&mut self) -> Vec<crate::kernel::termination::holds::HoldsQuestion>;
}

impl<'s> RecursionForRules<'s> for Typing<'_, 's> {
    fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong> {
        self.kept.recursion.callers.clear();
        self.kept.recursion.callee = None;
        // What an argument is of the parameters is read now, when what
        // the statement left open is filled: an argument a call leaves
        // out is an unknown where the call is typed.
        for (mention, parameters, arguments, instances) in
            std::mem::take(&mut self.kept.recursion.calls)
        {
            let parameters = self.kept.recursion.parameters[parameters].clone();
            let passed = self.read_later(&arguments, &parameters)?;
            self.kept.recursion.mentions[mention].call = Some(passed);
            self.kept.recursion.mentions[mention].handed = self.handed(&instances, &parameters)?;
        }
        // An erased callee that was not known where its call ended is read
        // now: `held` stands only on a value in hand, which the call did
        // not ask of its argument, and no program names `held` (it is not
        // public, LUS1004), so one filled with it is a fault of the rules.
        for function in std::mem::take(&mut self.kept.recursion.held_owed) {
            let callee = match self.converting().settled_forced(function) {
                Ok(callee) => callee,
                // Still open: the statement says what nothing filled.
                Err(Refusal::Stuck(_)) => continue,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            if let Some(rigid) = callee.member_applied(self.machine.region())
                && self.converting().known_name(rigid.global()) == Some(luminus_terms::Known::Held)
            {
                return Err(Wrong::HeldThroughUnknown);
            }
        }
        self.kept.recursion.parameters.clear();
        self.kept.recursion.stands_for.clear();
        self.kept.recursion.joins_walked.clear();
        self.kept.recursion.begun_bodies.clear();
        self.kept.recursion.bodies_from = self.kept.recursion.begun;
        self.kept.recursion.begun_labels.clear();
        Ok(std::mem::take(&mut self.kept.recursion.mentions))
    }

    fn take_logged_of(&mut self, member: Member) -> Result<Logged, Wrong> {
        let recursion = &mut self.kept.recursion;
        let calls = std::mem::take(&mut recursion.calls);
        let (own, others): (Vec<MentionCall>, Vec<MentionCall>) = calls
            .into_iter()
            .partition(|call| recursion.mentions[call.0].caller == member);
        recursion.calls = others;
        for (mention, parameters, arguments, instances) in own {
            let parameters = self.kept.recursion.parameters[parameters].clone();
            let passed = self.read_later(&arguments, &parameters)?;
            self.kept.recursion.mentions[mention].call = Some(passed);
            self.kept.recursion.mentions[mention].handed = self.handed(&instances, &parameters)?;
        }
        // The mentions left keep their order, and each call left the
        // index of its mention among them.
        let recursion = &mut self.kept.recursion;
        let mut moved = Vec::with_capacity(recursion.mentions.len());
        let mut mentions = Vec::new();
        let mut kept = Vec::new();
        for mention in std::mem::take(&mut recursion.mentions) {
            if mention.caller == member {
                moved.push(None);
                mentions.push(mention);
            } else {
                moved.push(Some(kept.len()));
                kept.push(mention);
            }
        }
        recursion.mentions = kept;
        for call in &mut recursion.calls {
            call.0 = moved[call.0].ok_or(Wrong::malformed())?;
        }
        recursion.callee = recursion.callee.and_then(|mention| moved[mention]);
        let (not_ending, left) = std::mem::take(&mut recursion.not_ending)
            .into_iter()
            .partition(|(of, _)| *of == member);
        recursion.not_ending = left;
        let (asked, left) = std::mem::take(&mut recursion.asked).into_iter().partition(
            |ask: &crate::kernel::termination::holds::HoldsQuestion| ask.member == member,
        );
        recursion.asked = left;
        Ok(Logged {
            mentions,
            not_ending,
            asked,
        })
    }

    fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        std::mem::take(&mut self.kept.recursion.not_ending)
    }

    fn take_asked(&mut self) -> Vec<crate::kernel::termination::holds::HoldsQuestion> {
        std::mem::take(&mut self.kept.recursion.asked)
    }
}
