//! Termination (`language/syntax.md`, Termination): a definition that
//! calls itself, alone or through a cycle of the definitions of its
//! block, ends.
//!
//! **The list.** A block states for each definition a list of measures
//! (`luminus_terms::Termination`): parameters of the definition and
//! ranks, which are numbers. A call from `f` to `g` inside one cycle is
//! smaller where the two lists, read together from the first place, come
//! to a place where `g`'s rank is lower than `f`'s, or where the argument
//! at `g`'s parameter is a piece of `f`'s parameter; at each place before
//! it the two ranks are equal, or the argument is `f`'s parameter itself.
//! The order is the lexicographic product of the order of the numbers
//! and of the order of pieces, both well founded, so no run calls
//! without end. Whoever writes the block finds the lists; the rules
//! compare each call with them and search nothing: the certificate of a
//! lexicographic order that Bulwahn, Krauss and Nipkow's
//! `lexicographic_order` finds for Isabelle ("Finding lexicographic
//! orders for termination proofs in Isabelle/HOL", 2007) and Lean's
//! `GuessLex` after it, with one measure for each function of a cycle.
//!
//! **A piece** is read off the value of the argument, so what computes to
//! a piece is one. It is: a field that a `match` or a statement that
//! takes a value apart bound out of the parameter or out of a piece; a
//! projection of the parameter or of a piece; a piece applied to
//! arguments, as `fuel.below(y, proof)`, which is smaller by the order
//! of a type whose constructors hold functions. The parameter itself
//! applied is no piece. A binding opens to its value. An argument comes
//! from one parameter at most: the walk follows what a field was taken
//! out of before the value a branch gave it.
//!
//! **Which calls.** A mention, in the declared type or the body of a
//! definition, of a definition of the block in work whose cycle is not
//! whole where the rules stand (`Check::stand_at`) is logged with the definition in work, and
//! the rule of a call adds what each argument is of the parameters of
//! that definition: the binders of the function its body is, and in its
//! declared type the binders of the function type it is as written
//! (`AwaitedSignature`), which stand at the same positions.
//! `stated_termination` reads the log of a member against the lists: a
//! mention of a definition whose cycle was whole earlier is free; one of
//! its own cycle is a call that is smaller. No place is exempt for being
//! one where nothing runs: conversion computes inside a type, so
//! `f = λn. Seen(f)` and `g = λn. Seen(g)` would compare `f(0)` with
//! `g(0)` without end. Rocq's guard checker reads binder types, return
//! clauses and propositions alike (`kernel/inductive.ml`,
//! `check_one_fix`), and its types of a fixpoint, as Lean's headers
//! (`Elab/MutualDef.lean`, `elabHeaders`), cannot name the functions;
//! Lean's structural recursion refuses a bare name anywhere in a body
//! (`Structural/BRecOn.lean`, `replaceRecApps`). Agda reads every body
//! so and leaves signatures unread (`Termination/TermCheck.hs`,
//! `termType`), whose soundness its issue 1556 leaves open. Reading a
//! declared type as a body is read takes the certificate of the lists to
//! signatures: a type is defined at a smaller stage than what reads it,
//! so a function and a lemma about it stand in one cycle.
//! The position at which a cycle was whole is the first rank of every
//! list, so what unfolds in an item was whole before the item, and
//! mentions nothing that reaches it.
//!
//! **A turn that waits** (`language/concurrency.md`, Waits). A join point
//! whose turns wait states the binder of the signals it waits on before its
//! list (`Descent::Waits`): a call goes down there where its argument is a
//! call of the member stated `Known::Wait` on that binder itself, or a
//! field of one, or a name bound to one, which keeps what it waited on
//! since a wait is no term (`Passed::Waited`, `bound_to_a_wait`); it is
//! equal there where it passes the binder, and then goes down by the list.
//! A wait leaves the places after it free. The bound the model asks of the
//! turn after a wait, below the rank of the frame that entered the loop
//! (`model/theories/waits/system.v`, the ceiling), is the reading of every
//! other call: one the loop makes of anything outside itself is read
//! against the binders of the body that entered it, which the loop reads
//! as they were and does not write. A wait counts only at its own loop: a
//! call of an outer join point from inside an inner one that calls itself
//! does not wait. The model's measure is the ceiling, then the waits left
//! to an activation, then the rank (`waits/termination.v`); the waits left
//! are finite by fairness alone, so the recursion is none of the logic and
//! such a join point never opens (`evaluate.rs`). This is Reinhard and
//! Jacobs's ghost signals ("Ghost signals: verifying termination of busy
//! waiting", CAV 2021) with the bound of a wait taken from the activation,
//! as `waits/system.v` states it, in place of a degree the thread spends.
//!
//! Time: for a mention O(1); for a call O(its arguments, and for each
//! the depth of the piece it is); to check a call O(the shorter list).
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

use luminus_terms::{Declaration, Measure, Member, Read};

use crate::rules::check::Check;
use crate::rules::count::Spot;
use crate::rules::run::{Part, Wrong};
use crate::rules::value::{Arguments, Elimination, Global, Head, Local, Neutral, Value};

/// What an argument of a call is of the parameters of the definition
/// whose body holds the call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Passed {
    /// Nothing the rule sees.
    Other,
    /// The parameter of that position itself.
    Same(u32),
    /// A piece of the parameter of that position.
    Piece(u32),
    /// A wait (`Known::Wait`) spent on the parameter of that position
    /// itself: a call of a join point that waits goes down by it.
    Waited(u32),
}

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
enum Argument {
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

/// What a body in work is the body of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Body {
    /// A definition of the block in work.
    Member(Member),
    /// A join point of a sequence (`join.rs`): its name, which a call of
    /// it is through.
    Join(Local),
}

/// A body in work.
#[derive(Clone)]
struct Caller {
    body: Body,
    /// Where its parameters are, in `Recursion::parameters`.
    parameters: usize,
    /// Its number among the bodies begun, which the function it awaits
    /// is given (`AwaitedBody`).
    serial: u64,
    /// For a join point, the arguments of each call of it, and whether
    /// the call stands inside a join point that calls itself, an inner
    /// loop: such a call is a call of the cycle, and never waits.
    calls: Vec<(Box<[Argument]>, bool)>,
    /// How many calls each body below it in the stack had when it began:
    /// those after are inside it.
    outer_calls: Vec<usize>,
}

/// The function a body in work is, before its rule starts: the one
/// function whose binders are the parameters the calls of that body are
/// read against. The step that begins the body makes it, and the rule of
/// a function is given it (`Check::function`): a function that is not
/// given it, as one written back or one walked in a type, is no body.
/// It is moved into the one rule that takes it, so no second function
/// claims the body.
#[must_use]
#[derive(Debug)]
pub struct AwaitedBody {
    serial: u64,
}

/// The declared type of the member whose body is in work, a function
/// type as written, before its rule starts: its binders are the
/// parameters the calls in it are read against, at the positions of
/// those of the body. `Check::signature_first` makes it, and the rule of
/// that one function type is given it (`Check::function_type`): a
/// function type that is not given it, as one inside that type, is no
/// signature.
#[must_use]
#[derive(Debug)]
pub struct AwaitedSignature {
    serial: u64,
}

/// The arguments of a call of a label, in the order of its parameters.
type LabelCall = Box<[Value]>;

pub(crate) struct Recursion {
    callers: Vec<Caller>,
    /// How many bodies were begun: the serial of the next.
    begun: u64,
    /// The binders of each body begun since the mentions were last
    /// taken, which what an argument is is read against.
    parameters: Vec<Vec<Local>>,
    mentions: Vec<CycleMention>,
    calls: Vec<MentionCall>,
    /// The mention typed last, which the call typed next may be of.
    callee: Option<usize>,
    /// Each place a body holds what may not end, with its definition
    /// (`holds.rs`), once for each such part.
    pub(crate) not_ending: Vec<(Member, luminus_terms::Holds)>,
    /// What a body held of a definition whose places were not stated
    /// yet, for the run that writes the block to answer (`holds.rs`).
    pub(crate) asked: Vec<crate::rules::holds::HoldsQuestion>,
    /// What the branches of the `match`es in work hold that may not end,
    /// innermost last: the value of a `match` holds what each holds.
    pub(crate) branch_held: Vec<crate::rules::holds::Holding>,
    /// Each label whose entry is walked, with the arguments of each
    /// call of it there.
    labels: Vec<(Local, Vec<LabelCall>)>,
    /// How many mentions of members of the block in work a value
    /// written back wrote (`quote.rs`): no rule wrote those, so whoever
    /// hands such a value to a rule has it read (`Check::written_back`).
    pub(crate) own_written: u64,
    /// Each parameter of a label or of a join point, with what each call
    /// of it gave it: what it is of the binders of a body is the least of
    /// those.
    stands_for: Vec<(Local, Vec<Value>)>,
    /// Each join point whose function was walked, with its binders: a
    /// call of it after gives each binder a value it stands for.
    joins_walked: Vec<(Local, Vec<Local>)>,
    /// Each name of a statement bound to a call of the member stated
    /// `Known::Wait`, which is no term, with the argument it spent a wait
    /// of.
    waited: Vec<(Local, Value)>,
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
    branch_held: Vec<crate::rules::holds::Holding>,
    labels: Vec<(Local, Vec<LabelCall>)>,
    own_written: u64,
    stands_for: Vec<(Local, Vec<Value>)>,
    joins_walked: Vec<(Local, Vec<Local>)>,
    waited: usize,
}

impl Recursion {
    pub(crate) fn new() -> Self {
        Self {
            callers: Vec::new(),
            begun: 0,
            parameters: Vec::new(),
            mentions: Vec::new(),
            calls: Vec::new(),
            callee: None,
            not_ending: Vec::new(),
            asked: Vec::new(),
            branch_held: Vec::new(),
            labels: Vec::new(),
            own_written: 0,
            stands_for: Vec::new(),
            joins_walked: Vec::new(),
            waited: Vec::new(),
        }
    }

    /// The state to come back to (`Check::checkpoint`): what is logged
    /// by its length, and the rest by a copy.
    pub(crate) fn mark(&self) -> RecursionMark
where {
        let Self {
            callers,
            begun: _,
            parameters,
            mentions,
            calls,
            callee,
            not_ending,
            asked,
            branch_held,
            labels,
            own_written,
            stands_for,
            joins_walked,
            waited,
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
            labels: labels.clone(),
            own_written: *own_written,
            stands_for: stands_for.clone(),
            joins_walked: joins_walked.clone(),
            waited: waited.len(),
        }
    }

    pub(crate) fn back(&mut self, mark: RecursionMark) {
        let RecursionMark {
            callers,
            parameters,
            mentions,
            calls,
            callee,
            not_ending,
            asked,
            branch_held,
            labels,
            own_written,
            stands_for,
            joins_walked,
            waited,
        } = mark;
        self.callers = callers;
        self.parameters = parameters;
        self.mentions.truncate(mentions);
        self.calls.truncate(calls);
        self.callee = callee;
        self.not_ending.truncate(not_ending);
        self.asked.truncate(asked);
        self.branch_held = branch_held;
        self.labels = labels;
        self.own_written = own_written;
        self.stands_for = stands_for;
        self.joins_walked = joins_walked;
        self.waited.truncate(waited);
    }
}

impl<'s> Check<'s> {
    /// Says that what is walked until `caller_ends` is the body of a
    /// definition of the block in work.
    pub fn caller_begins(&mut self, member: Member) {
        let _ = self.body_begins(Body::Member(member));
    }

    /// Says that what is walked until `caller_ends` is the body of a
    /// definition of the block in work, a function: the answer is given
    /// to its rule, whose binders are then the parameters its calls are
    /// compared with.
    pub fn function_caller_begins(&mut self, member: Member) -> AwaitedBody {
        self.body_begins(Body::Member(member))
    }

    fn body_begins(&mut self, body: Body) -> AwaitedBody {
        let recursion = &mut self.recursion;
        recursion.parameters.push(Vec::new());
        let serial = recursion.begun;
        recursion.begun += 1;
        let outer_calls = recursion
            .callers
            .iter()
            .map(|caller| caller.calls.len())
            .collect();
        recursion.callers.push(Caller {
            body,
            parameters: recursion.parameters.len() - 1,
            serial,
            calls: Vec::new(),
            outer_calls,
        });
        AwaitedBody { serial }
    }

    /// Says that the walk of the body in work begins with the declared
    /// type of its member, a function type as written: the answer is
    /// given to its rule, whose binders are then the parameters the calls
    /// in it are read against. Where no body is in work, no rule takes
    /// the answer.
    pub fn signature_first(&self) -> AwaitedSignature {
        let serial = self
            .recursion
            .callers
            .last()
            .map_or(u64::MAX, |caller| caller.serial);
        AwaitedSignature { serial }
    }

    pub fn caller_ends(&mut self) {
        self.recursion.callers.pop();
    }

    /// Says that what is walked until `join_body_calls` ends it is the
    /// function of the join point `local`, which is given the answer.
    pub(crate) fn join_body_begins(&mut self, local: Local) -> AwaitedBody {
        self.body_begins(Body::Join(local))
    }

    /// What each argument of each call of the join point in work in its
    /// function is, of its binders; `ends` says its function is walked,
    /// and it is in work no more.
    pub(crate) fn join_body_calls(&mut self, ends: bool) -> Result<Vec<Box<[Passed]>>, Wrong> {
        let caller = match self.recursion.callers.last() {
            Some(caller) if matches!(caller.body, Body::Join(_)) => caller,
            _ => return Err(Wrong::Malformed),
        };
        let (parameters, calls) = (
            self.recursion.parameters[caller.parameters].clone(),
            caller.calls.clone(),
        );
        if ends {
            // A join point its function never calls takes its binders
            // from the calls after it alone: each stands for the least of
            // what those give it. One that calls itself gives them other
            // values on each turn, which no call outside it shows.
            if let Some(Caller {
                body: Body::Join(local),
                outer_calls,
                ..
            }) = self.recursion.callers.pop()
            {
                if calls.is_empty() {
                    self.recursion
                        .joins_walked
                        .push((local, parameters.clone()));
                } else {
                    // An inner loop: a call of an outer one from inside
                    // it goes down (`language/concurrency.md`, A turn
                    // that waits).
                    for (outer, since) in self.recursion.callers.iter_mut().zip(outer_calls) {
                        for call in outer.calls.iter_mut().skip(since) {
                            call.1 = true;
                        }
                    }
                }
            }
        }
        calls
            .iter()
            .map(|(arguments, inner)| {
                let passed = self.read_later(arguments, &parameters)?;
                Ok(if *inner {
                    passed
                        .iter()
                        .map(|&passed| match passed {
                            Passed::Waited(_) => Passed::Other,
                            passed => passed,
                        })
                        .collect()
                } else {
                    passed
                })
            })
            .collect()
    }

    /// What each argument is, those left to be read read now.
    fn read_later(
        &mut self,
        arguments: &[Argument],
        parameters: &[Local],
    ) -> Result<Box<[Passed]>, Wrong> {
        arguments
            .iter()
            .map(|&argument| match argument {
                Argument::Read(passed) => Ok(passed),
                Argument::Later(value) => self.passed(value, parameters),
            })
            .collect()
    }

    /// Says that the rules stand at another position of the block than
    /// before: a cycle of calls was closed, or a type or a body written
    /// elsewhere is taken up. What was kept of a read of a member of the
    /// block in work is forgotten, since its declaration and whether it
    /// unfolds may not be the same (`answers.rs`).
    pub fn position_moved(&mut self) {
        self.state.region.position_moved();
    }

    /// The mentions logged since they were last taken, in the order
    /// typed. No body is in work after.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong> {
        self.recursion.callers.clear();
        self.recursion.callee = None;
        // What an argument is of the parameters is read now, when what
        // the statement left open is filled: an argument a call leaves
        // out is an unknown where the call is typed.
        for (mention, parameters, arguments, instances) in std::mem::take(&mut self.recursion.calls)
        {
            let parameters = self.recursion.parameters[parameters].clone();
            let passed = self.read_later(&arguments, &parameters)?;
            self.recursion.mentions[mention].call = Some(passed);
            self.recursion.mentions[mention].handed = self.handed(&instances, &parameters)?;
        }
        self.recursion.parameters.clear();
        self.recursion.stands_for.clear();
        self.recursion.joins_walked.clear();
        Ok(std::mem::take(&mut self.recursion.mentions))
    }

    /// The function whose rule starts is the body `awaited`, which must
    /// be the body in work. The answer says what that body is: of a
    /// definition, or of a join point, whose function is counted as one
    /// (`count.rs`).
    pub(crate) fn function_of_caller(&mut self, awaited: AwaitedBody) -> Result<bool, Wrong> {
        let caller = match self.recursion.callers.last_mut() {
            Some(caller) if caller.serial == awaited.serial => caller,
            _ => return Err(Wrong::Malformed),
        };
        let join = matches!(caller.body, Body::Join(_));
        self.fresh_parameters();
        Ok(join)
    }

    /// The function type whose rule starts is the declared type
    /// `awaited`, of the member in work, whose binders are then its
    /// parameters.
    pub(crate) fn signature_of_caller(&mut self, awaited: AwaitedSignature) -> Result<(), Wrong> {
        match self.recursion.callers.last() {
            Some(caller) if caller.serial == awaited.serial => {}
            _ => return Err(Wrong::Malformed),
        }
        self.fresh_parameters();
        Ok(())
    }

    /// Gives the body in work a new list of parameters, which the binders
    /// of the function or the function type whose rule starts fill.
    fn fresh_parameters(&mut self) {
        let parameters = &mut self.recursion.parameters;
        if let Some(caller) = self.recursion.callers.last_mut()
            && !parameters[caller.parameters].is_empty()
        {
            parameters.push(Vec::new());
            caller.parameters = parameters.len() - 1;
        }
    }

    /// A binder of the function that is the body in work.
    pub(crate) fn parameter_of_caller(&mut self, local: Value) {
        if let (Some(caller), Value::Local(local)) = (self.recursion.callers.last(), local) {
            self.recursion.parameters[caller.parameters].push(local);
        }
    }

    /// Says that what may not end stands here, in the body in work, and
    /// holds no field of a value: its definition may not end, and it is
    /// refused where nothing runs.
    pub(crate) fn may_not_end(&mut self) {
        if let Some((member, _)) = self.member_in_work() {
            self.recursion.not_ending.push((
                member,
                luminus_terms::Holds {
                    at: Box::default(),
                    through: None,
                },
            ));
        }
        self.may_not_end_here();
    }

    /// The places the bodies held what may not end, each with its
    /// definition, since they were last taken.
    pub fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        std::mem::take(&mut self.recursion.not_ending)
    }

    /// What the bodies held of definitions whose places were not stated
    /// yet, since they were last taken.
    pub fn take_asked(&mut self) -> Vec<crate::rules::holds::HoldsQuestion> {
        std::mem::take(&mut self.recursion.asked)
    }

    /// The innermost body in work of a definition.
    pub(crate) fn member_in_work(&self) -> Option<(Member, usize)> {
        self.recursion
            .callers
            .iter()
            .rev()
            .find_map(|caller| match caller.body {
                Body::Member(member) => Some((member, caller.parameters)),
                Body::Join(_) => None,
            })
    }

    /// Says that a field was bound out of a value: it is a piece of
    /// what that value is.
    /// The rule of a mention, for a definition of the block in work
    /// mentioned in a body: where its cycle is not whole, the mention is
    /// logged.
    pub(crate) fn mention_in_cycle(&mut self, global: Global) {
        let Some((caller, _)) = self.member_in_work() else {
            return;
        };
        if self.state.block_of(global).is_some() || self.state.whole(&self.work, global.member) {
            return;
        }
        // A `type` declared ahead, before its statement, is no
        // definition: the block holds it as the former it becomes.
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::Definition { .. } | Declaration::Declared { .. })
        ) || matches!(
            self.work.declaration(global.member),
            Some(Declaration::Former { .. })
        ) {
            return;
        }
        self.recursion.callee = Some(self.recursion.mentions.len());
        self.recursion.mentions.push(CycleMention {
            caller,
            callee: global.member,
            place: self.count.place,
            call: None,
            handed: Box::default(),
        });
    }

    /// The mention the function of a call is, where it was logged: the
    /// function is the definition alone, mentioned last.
    pub(crate) fn callee_in_cycle(&mut self, function: Value) -> Result<Option<usize>, Wrong> {
        let Some(mention) = self.recursion.callee.take() else {
            return Ok(None);
        };
        let Value::Neutral(neutral) = self.state.force(&self.work, function)? else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (Head::Definition(definition), None, None) = (node.head, node.of, node.elimination)
        else {
            return Ok(None);
        };
        let global = definition.global();
        let of_mention = self.state.block_of(global).is_none()
            && self.recursion.mentions[mention].callee == global.member;
        Ok(of_mention.then_some(mention))
    }

    /// Writes on a mention that it is the function of a call, with what
    /// each argument is.
    pub(crate) fn called_in_cycle(
        &mut self,
        mention: usize,
        arguments: Arguments,
        instances: Instances,
    ) -> Result<(), Wrong> {
        let (_, parameters) = self.member_in_work().ok_or(Wrong::Malformed)?;
        let mut read = self.arguments_of(arguments, parameters)?;
        // Inside the function of a join point, an argument read as no
        // piece may be one of a binder of the join point, which the calls
        // of it, written after, give what it stands for: it is read
        // again when the mentions are taken.
        let in_join = self
            .recursion
            .callers
            .iter()
            .any(|caller| matches!(caller.body, Body::Join(_)));
        if in_join {
            for (position, argument) in read.iter_mut().enumerate() {
                if matches!(argument, Argument::Read(Passed::Other)) {
                    let value = self
                        .state
                        .region
                        .value(arguments.start + position as u32)
                        .ok_or(Wrong::Malformed)?;
                    *argument = Argument::Later(value);
                }
            }
        }
        let arguments = read;
        self.recursion
            .calls
            .push((mention, parameters, arguments, instances));
        Ok(())
    }

    /// Says that the entry of a label is walked until `label_entered`:
    /// what a call of it gives each parameter is kept.
    /// Whether a callee is a label whose entry is walked: a call of it is
    /// a jump to the rest of its sequence, and no call of a function.
    /// O(the labels in work).
    pub(crate) fn jumps_to(&self, function: Value) -> bool {
        matches!(function, Value::Local(local)
            if self.recursion.labels.iter().any(|(label, _)| *label == local))
    }

    pub(crate) fn label_entry_begins(&mut self, label: Local) {
        self.recursion.labels.push((label, Vec::new()));
    }

    /// The entry of the label walked last ends: each of its parameters,
    /// in order, stands for what the calls of the entry gave it. A label
    /// is called nowhere else, so that is every value it takes.
    pub(crate) fn label_entered(&mut self, parameters: &[Value]) {
        let Some((_, calls)) = self.recursion.labels.pop() else {
            return;
        };
        for (position, parameter) in parameters.iter().enumerate() {
            if let Value::Local(local) = *parameter {
                let given = calls
                    .iter()
                    .filter_map(|arguments| arguments.get(position).copied())
                    .collect();
                self.recursion.stands_for.push((local, given));
            }
        }
    }

    /// A call whose function is a join point in work, kept with it; or a
    /// label whose entry is walked, whose arguments are kept for its
    /// parameters.
    pub(crate) fn join_called(
        &mut self,
        function: Value,
        arguments: Arguments,
    ) -> Result<(), Wrong> {
        let Value::Local(local) = function else {
            return Ok(());
        };
        if let Some(at) = self
            .recursion
            .labels
            .iter()
            .rposition(|(label, _)| *label == local)
        {
            let given = (0..arguments.count)
                .map(|position| {
                    self.state
                        .region
                        .value(arguments.start + position)
                        .ok_or(Wrong::Malformed)
                })
                .collect::<Result<Box<[_]>, _>>()?;
            self.recursion.labels[at].1.push(given);
            return Ok(());
        }
        let Some(at) = self
            .recursion
            .callers
            .iter()
            .rposition(|caller| caller.body == Body::Join(local))
        else {
            // A join point whose function was walked: each binder stands
            // for what the call gives it, among what the others gave.
            if let Some(walked) = self
                .recursion
                .joins_walked
                .iter()
                .rposition(|(join, _)| *join == local)
            {
                let binders = self.recursion.joins_walked[walked].1.clone();
                for (position, binder) in binders.into_iter().enumerate() {
                    let given = self
                        .state
                        .region
                        .value(arguments.start + position as u32)
                        .ok_or(Wrong::Malformed)?;
                    match self
                        .recursion
                        .stands_for
                        .iter_mut()
                        .rfind(|(parameter, _)| *parameter == binder)
                    {
                        Some((_, values)) => values.push(given),
                        None => self.recursion.stands_for.push((binder, vec![given])),
                    }
                }
            }
            return Ok(());
        };
        let parameters = self.recursion.callers[at].parameters;
        let arguments = self.arguments_of(arguments, parameters)?;
        self.recursion.callers[at].calls.push((arguments, false));
        Ok(())
    }

    /// What each argument of a call is of the parameters of a body in
    /// work, where the call stands, under what the branches around it
    /// learned; an unknown is read when its statement ends.
    fn arguments_of(
        &mut self,
        arguments: Arguments,
        parameters: usize,
    ) -> Result<Box<[Argument]>, Wrong> {
        let parameters = self.recursion.parameters[parameters].clone();
        (0..arguments.count)
            .map(|position| {
                let value = self
                    .state
                    .region
                    .value(arguments.start + position)
                    .ok_or(Wrong::Malformed)?;
                let forced = self.state.force(&self.work, value)?;
                Ok(if self.state.flexible(forced).is_some() {
                    Argument::Later(value)
                } else {
                    Argument::Read(self.passed(value, &parameters)?)
                })
            })
            .collect()
    }

    /// Each instance binder among `parameters` that the argument of an
    /// instance binder names, read when the mentions are taken: the
    /// argument is that binder itself, a binding opening to its value, or
    /// a piece of it, which do not grow; or it grows from it
    /// (`language/values.md`, Keys). O(each argument).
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
            let mut itself = self.state.force(&self.work, value)?;
            while let Value::Local(local) = itself
                && let Some(bound) = self.state.opened_local(local)
            {
                itself = self.state.force(&self.work, bound)?;
            }
            for local in self.locals_named(value)? {
                let Some(from) = parameters.iter().position(|parameter| *parameter == local) else {
                    continue;
                };
                if !self.is_constant(local) {
                    continue;
                }
                handed.push(Handed {
                    from: from as u32,
                    to,
                    grows: !matches!(itself, Value::Local(named) if named == local),
                });
            }
        }
        Ok(handed.into())
    }

    /// What a value is of `parameters`. O(the depth of the piece).
    fn passed(&mut self, mut value: Value, parameters: &[Local]) -> Result<Passed, Wrong> {
        // Whether the value is below what the walk stands at, and
        // whether it is so only if what the walk stands at is a piece:
        // it was reached by applying it.
        let (mut strict, mut applied) = (false, false);
        loop {
            self.state.step()?;
            value = self.state.force(&self.work, value)?;
            match value {
                Value::Local(local) => {
                    if let Some(position) = parameters.iter().position(|own| *own == local) {
                        let position = position as u32;
                        return Ok(match (applied, strict) {
                            (true, _) => Passed::Other,
                            (false, true) => Passed::Piece(position),
                            (false, false) => Passed::Same(position),
                        });
                    }
                    if let Some(&(_, waits)) = self
                        .recursion
                        .waited
                        .iter()
                        .rfind(|(name, _)| *name == local)
                    {
                        let passed = self.nested(|check| check.passed(waits, parameters))?;
                        return Ok(match (passed, applied) {
                            (Passed::Same(position), false) => Passed::Waited(position),
                            _ => Passed::Other,
                        });
                    }
                    if let Some(from) = self.state.region.locals[local.0].origin.taken_from() {
                        (strict, applied) = (true, false);
                        value = from;
                    } else if let Some(bound) = self.state.opened_local(local) {
                        value = bound;
                    } else if let Some(at) = self
                        .recursion
                        .stands_for
                        .iter()
                        .rposition(|(parameter, _)| *parameter == local)
                    {
                        // A parameter of a label, or of a join point its
                        // function does not call, is the least of what the
                        // calls of it gave it.
                        let given = self.recursion.stands_for[at].1.clone();
                        let mut least = None;
                        for value in given {
                            let passed = self.nested(|check| check.passed(value, parameters))?;
                            least = Some(match (least, passed) {
                                (None, passed) => passed,
                                (Some(Passed::Piece(one)), Passed::Piece(other))
                                    if one == other =>
                                {
                                    Passed::Piece(one)
                                }
                                (
                                    Some(Passed::Piece(one) | Passed::Same(one)),
                                    Passed::Piece(other) | Passed::Same(other),
                                ) if one == other => Passed::Same(one),
                                _ => Passed::Other,
                            });
                        }
                        return Ok(match (least.unwrap_or(Passed::Other), applied, strict) {
                            (_, true, _) | (Passed::Other, _, _) | (Passed::Waited(_), _, true) => {
                                Passed::Other
                            }
                            (Passed::Same(position) | Passed::Piece(position), false, true) => {
                                Passed::Piece(position)
                            }
                            (passed, false, false) => passed,
                        });
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Neutral(neutral) => {
                    if let Some(opened) = self.state.unfolded(&self.work, neutral)? {
                        value = opened;
                    } else if let Some(waits) = self.waited_on(value) {
                        // A wait spent on a parameter itself, or a field
                        // of its result.
                        let passed = self.nested(|check| check.passed(waits, parameters))?;
                        return Ok(match (passed, applied) {
                            (Passed::Same(position), false) => Passed::Waited(position),
                            _ => Passed::Other,
                        });
                    } else if let Some((local, projected)) = self.made_of(neutral) {
                        if projected {
                            (strict, applied) = (true, false);
                        } else {
                            applied = true;
                        }
                        value = Value::Local(local);
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Rigid(_) => {
                    return Ok(match self.waited_on(value) {
                        Some(waits) => {
                            match (
                                self.nested(|check| check.passed(waits, parameters))?,
                                applied,
                            ) {
                                (Passed::Same(position), false) => Passed::Waited(position),
                                _ => Passed::Other,
                            }
                        }
                        None => Passed::Other,
                    });
                }
                _ => return Ok(Passed::Other),
            }
        }
    }

    /// A name bound to `value`, which is no term: where it is a wait, the
    /// name keeps the argument it spent a wait of. O(the value forced to
    /// its head: a call that is no term opens no definition).
    pub(crate) fn bound_to_a_wait(&mut self, name: Value, value: Value) -> Result<(), Wrong> {
        if let Value::Local(local) = name {
            let value = self.state.force(&self.work, value)?;
            if let Some(waits) = self.waited_on(value) {
                self.recursion.waited.push((local, waits));
            }
        }
        Ok(())
    }

    /// Where a value is a call of the member stated `Known::Wait`, or a
    /// field of its result, its argument at the binder it spends a wait
    /// of. A call of a declared member is rigid, and a field of it waits
    /// on it. O(1).
    fn waited_on(&self, value: Value) -> Option<Value> {
        let region = &self.state.region;
        let (global, arguments) = match value {
            Value::Rigid(rigid) => {
                let node = region.rigids[rigid.0];
                (node.global(), node.arguments?)
            }
            Value::Neutral(neutral) => {
                let mut node = region.neutrals[neutral.0];
                let mut eliminations = Vec::new();
                loop {
                    eliminations.push(node.elimination);
                    match node.of {
                        Some(of) => node = region.neutrals[of.0],
                        None => break,
                    }
                }
                // The head, then an application where it is a definition,
                // then a field at most.
                let eliminations: Vec<_> = eliminations.into_iter().rev().flatten().collect();
                match (node.head, eliminations.as_slice()) {
                    (Head::Member(rigid), [] | [Elimination::Project(_)]) => {
                        let node = region.rigids[rigid.0];
                        (node.global(), node.arguments?)
                    }
                    (
                        Head::Definition(mention),
                        [Elimination::Apply(arguments)]
                        | [Elimination::Apply(arguments), Elimination::Project(_)],
                    ) => (mention.global(), *arguments),
                    _ => return None,
                }
            }
            _ => return None,
        };
        let Some(luminus_terms::Known::Wait { at }) = self.state.known(&self.work, global) else {
            return None;
        };
        if u32::from(at) >= arguments.count {
            return None;
        }
        region.value(arguments.start + u32::from(at))
    }

    /// The variable a value that waits is made of by projections and
    /// applications alone, and whether the first of them is a
    /// projection. O(the eliminations).
    fn made_of(&self, neutral: Neutral) -> Option<(Local, bool)> {
        let local = self.state.region.piece_of(Value::Neutral(neutral))?;
        let mut at = neutral;
        while let Some(of) = self.state.region.neutrals[at.0].of {
            at = of;
        }
        let projected = matches!(
            self.state.region.neutrals[at.0].elimination,
            Some(Elimination::Project(_))
        );
        Some((local, projected))
    }

    /// Checks the mentions logged for a member of the block in work
    /// against the lists the block states.
    ///
    /// # Errors
    ///
    /// `Recursion` where a mention goes to a definition whose cycle was
    /// whole later, or to one of its own cycle and is no call that is
    /// smaller; `Position` where the member's body was not written
    /// before its cycle was whole.
    pub fn stated_termination(
        &self,
        member: Member,
        mentions: &[CycleMention],
    ) -> Result<(), Wrong> {
        let root = &self.work;
        let Some(Declaration::Definition { .. }) = root.declaration(member) else {
            return Ok(());
        };
        let own = root.termination(member).ok_or(Wrong::Position)?;
        let written = root.written(member).ok_or(Wrong::Position)?;
        if written.defined >= own.closed {
            return Err(Wrong::Position);
        }
        for mention in mentions.iter().filter(|mention| mention.caller == member) {
            let other = root.termination(mention.callee).ok_or(Wrong::Recursion)?;
            if other.closed < own.closed {
                continue;
            }
            let smaller = other.closed == own.closed
                && mention
                    .call
                    .as_deref()
                    .is_some_and(|passed| goes_down(&own.order, &other.order, passed));
            if !smaller {
                return Err(Wrong::Recursion);
            }
        }
        Ok(())
    }
}

/// Whether a call is smaller: `caller` and `callee` are the lists of the
/// two definitions, and `passed` what each argument of the call is.
/// O(the shorter list).
#[must_use]
pub fn goes_down(caller: &[Measure], callee: &[Measure], passed: &[Passed]) -> bool {
    for pair in caller.iter().zip(callee) {
        match pair {
            (Measure::Rank(from), Measure::Rank(to)) => {
                if to < from {
                    return true;
                }
                if to > from {
                    return false;
                }
            }
            (Measure::Parameter(own), Measure::Parameter(given)) => {
                match passed.get(*given as usize) {
                    Some(Passed::Piece(of)) if of == own => return true,
                    Some(Passed::Same(of)) if of == own => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}

/// How each call of a join point inside its function goes down
/// (`language/values.md`, How it ends; `language/concurrency.md`, Waits).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Descent<'a> {
    /// By the binders of these positions, in lexicographic order.
    Order(&'a [u32]),
    /// By a wait on a signal of the binder at `waits`, or else, passing
    /// that binder as it is, by `order`. A wait leaves the places after
    /// it free: the next turn may have any measure. The bound the turn
    /// keeps is that every call it makes outside itself is read against
    /// the binders of the body that entered it, which it does not write.
    Waits { waits: u32, order: &'a [u32] },
    /// Not shown to: `unbounded`.
    Unbounded,
}

impl Descent<'_> {
    /// Whether a call that passes `passed` goes down. O(the order).
    #[must_use]
    pub fn goes_down(self, passed: &[Passed]) -> bool {
        let by_order = |order: &[u32]| {
            let measures: Vec<Measure> = order.iter().map(|&at| Measure::Parameter(at)).collect();
            goes_down(&measures, &measures, passed)
        };
        match self {
            Self::Order(order) => by_order(order),
            Self::Waits { waits, order } => match passed.get(waits as usize) {
                Some(Passed::Waited(of)) => *of == waits,
                Some(Passed::Same(of)) => *of == waits && by_order(order),
                _ => false,
            },
            Self::Unbounded => false,
        }
    }

    /// The statement that states it.
    #[must_use]
    pub fn stated(self) -> luminus_terms::JoinEnds {
        match self {
            Self::Order(order) => luminus_terms::JoinEnds::Order(order.to_vec()),
            Self::Waits { waits, order } => luminus_terms::JoinEnds::Waits {
                waits,
                order: order.to_vec(),
            },
            Self::Unbounded => luminus_terms::JoinEnds::Unbounded,
        }
    }
}
