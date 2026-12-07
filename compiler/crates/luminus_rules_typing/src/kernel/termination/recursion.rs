//! What termination logs while a block is typed (`Recursion`): the
//! mentions of a definition of a cycle not whole yet, each with what its
//! arguments are of the parameters, and what a member's check takes of
//! them when it ends (`take_mentions`, `take_logged_of`). The bodies in
//! work are `bodies.rs`'s part, and what the parts in work hold is
//! `holds.rs`'s.
//!
//! Time: O(1) to log a mention; O(the mentions logged) to take them.
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

use crate::kernel::layer::Typing;
use crate::kernel::termination::arguments::Passed;
use crate::value::{Local, Value};
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_use_count::CountReads;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_structures::Part;
use luminus_terms::Member;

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
/// parameters it is read against are in `Bodies::parameters`, the
/// arguments, and where the call is compiled each argument of an
/// instance binder of the callee, by its position.
pub(super) type MentionCall = (usize, usize, Box<[Argument]>, Instances);

/// The argument of each instance binder of a callee, by its position.
pub(crate) type Instances = Box<[(u32, Value)]>;

/// The arguments of a call of a label, in the order of its parameters.
pub(super) type LabelCall = Box<[Value]>;

/// What termination logs while a block is typed, for the check of each
/// member to take when its cycle closes (`take_mentions`,
/// `take_logged_of`): the mentions of a definition of a cycle not whole
/// yet and the calls they are the function of, the places a body holds
/// what may not end, what it held of a definition whose places were not
/// stated yet, and the erased callees not known where their call ended.
/// Written by the methods of this module alone.
pub(crate) struct Recursion {
    mentions: Vec<CycleMention>,
    calls: Vec<MentionCall>,
    /// Each place a body holds what may not end, with its definition
    /// (`holds.rs`), once for each such part.
    not_ending: Vec<(Member, luminus_terms::Holds)>,
    /// What a body held of a definition whose places were not stated
    /// yet, for the run that writes the block to answer (`holds.rs`).
    asked: Vec<crate::kernel::termination::holds::HoldsQuestion>,
    /// The callee of each erased call that was an unknown where the call
    /// ended (`call.rs`, `Callee::ErasedUnknown`), which `held` may fill:
    /// asked where the open entries of the statement are filled
    /// (`take_mentions`).
    held_owed: Vec<Value>,
}

/// What `Recursion::mark` keeps, to come back to.
pub(crate) struct RecursionMark {
    mentions: usize,
    calls: usize,
    not_ending: usize,
    asked: usize,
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
            mentions: Vec::new(),
            calls: Vec::new(),
            not_ending: Vec::new(),
            asked: Vec::new(),
            held_owed: Vec::new(),
        }
    }

    /// Logs a mention, and gives its number. O(1).
    pub(super) fn log_mention(&mut self, mention: CycleMention) -> usize {
        self.mentions.push(mention);
        self.mentions.len() - 1
    }

    /// The member a mention logged mentions. O(1).
    pub(super) fn mentioned(&self, mention: usize) -> Member {
        self.mentions[mention].callee
    }

    /// Logs that a mention is the function of a call. O(1).
    pub(super) fn log_call(&mut self, call: MentionCall) {
        self.calls.push(call);
    }

    /// Logs a place a body of `member` holds what may not end. O(1).
    pub(super) fn may_not_end(&mut self, member: Member, holds: luminus_terms::Holds) {
        self.not_ending.push((member, holds));
    }

    /// Logs what a body held of a definition whose places were not
    /// stated yet. O(1).
    pub(super) fn ask(&mut self, question: crate::kernel::termination::holds::HoldsQuestion) {
        self.asked.push(question);
    }

    /// Logs the callee of an erased call that was an unknown where the
    /// call ended. O(1).
    pub(crate) fn held_owed(&mut self, function: Value) {
        self.held_owed.push(function);
    }
}

/// What is logged comes back by its length.
impl Part for Recursion {
    type Mark = RecursionMark;

    fn mark(&mut self) -> RecursionMark {
        let Self {
            mentions,
            calls,
            not_ending,
            asked,
            held_owed,
        } = self;
        RecursionMark {
            mentions: mentions.len(),
            calls: calls.len(),
            not_ending: not_ending.len(),
            asked: asked.len(),
            held_owed: held_owed.len(),
        }
    }

    fn keep(&mut self, _: RecursionMark) {}

    fn back(&mut self, mark: RecursionMark) {
        let RecursionMark {
            mentions,
            calls,
            not_ending,
            asked,
            held_owed,
        } = mark;
        self.mentions.truncate(mentions);
        self.calls.truncate(calls);
        self.not_ending.truncate(not_ending);
        self.asked.truncate(asked);
        self.held_owed.truncate(held_owed);
    }
}

impl<'s> Typing<'_, 's> {
    /// Reads what each argument of a call logged is of the parameters
    /// of its body, and what it hands each instance binder, now that what
    /// the statement left open is filled. O(its arguments).
    fn read_call(
        &mut self,
        mention: usize,
        parameters: usize,
        arguments: &[Argument],
        instances: &[(u32, Value)],
    ) -> Result<(), Wrong> {
        let parameters = self.kept.bodies().parameters(parameters).to_vec();
        let passed = self.read_later(arguments, &parameters)?;
        let handed = self.handed(instances, &parameters)?;
        let logged = &mut self.kept.recursion_mut().mentions[mention];
        logged.call = Some(passed);
        logged.handed = handed;
        Ok(())
    }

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
        self.kept.bodies_mut().leave_all();
        // What an argument is of the parameters is read now, when what
        // the statement left open is filled: an argument a call leaves
        // out is an unknown where the call is typed.
        for (mention, parameters, arguments, instances) in
            std::mem::take(&mut self.kept.recursion_mut().calls)
        {
            self.read_call(mention, parameters, &arguments, &instances)?;
        }
        // An erased callee that was not known where its call ended is read
        // now: `held` stands only on a value in hand, which the call did
        // not ask of its argument, and no program names `held` (it is not
        // public, LUS1004), so one filled with it is a fault of the rules.
        for function in std::mem::take(&mut self.kept.recursion_mut().held_owed) {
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
        self.kept.bodies_mut().statement_ends();
        Ok(std::mem::take(&mut self.kept.recursion_mut().mentions))
    }

    fn take_logged_of(&mut self, member: Member) -> Result<Logged, Wrong> {
        let recursion = self.kept.recursion_mut();
        let calls = std::mem::take(&mut recursion.calls);
        let (own, others): (Vec<MentionCall>, Vec<MentionCall>) = calls
            .into_iter()
            .partition(|call| recursion.mentions[call.0].caller == member);
        recursion.calls = others;
        for (mention, parameters, arguments, instances) in own {
            self.read_call(mention, parameters, &arguments, &instances)?;
        }
        // The mentions left keep their order, and each call left the
        // index of its mention among them.
        let recursion = self.kept.recursion_mut();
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
        let (not_ending, left) = std::mem::take(&mut recursion.not_ending)
            .into_iter()
            .partition(|(of, _)| *of == member);
        recursion.not_ending = left;
        let (asked, left) = std::mem::take(&mut recursion.asked).into_iter().partition(
            |ask: &crate::kernel::termination::holds::HoldsQuestion| ask.member == member,
        );
        recursion.asked = left;
        self.kept
            .bodies_mut()
            .callee_moved(|mention| moved[mention]);
        Ok(Logged {
            mentions,
            not_ending,
            asked,
        })
    }

    fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        std::mem::take(&mut self.kept.recursion_mut().not_ending)
    }

    fn take_asked(&mut self) -> Vec<crate::kernel::termination::holds::HoldsQuestion> {
        std::mem::take(&mut self.kept.recursion_mut().asked)
    }
}
