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
//! **A wait.** An argument that is the known `waited` applied, whose
//! `Obligations` is a parameter itself and whose signals mention no
//! parameter, is `Passed::Waited`: no piece, and what a turn that waits
//! gives (`join.rs`).
//!
//! **A turn of a server loop.** An argument that is the known
//! `progressed` applied, whose first argument, the trace at the head of
//! the turn, converts with the trace of the type of an `Effects` among
//! the parameters, is `Passed::Progressed` of that parameter: no piece,
//! and what a turn of a server loop gives (`join.rs`). It is read
//! through the casts a path of a loop's head writes on the token; nothing
//! else is.
//!
//! **Which calls.** A mention, in the declared type or the body of a
//! definition, of a definition of the block in work whose cycle is not
//! whole is logged with the definition in work, and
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
//! (`Stopping/MutualDef.lean`, `elabHeaders`), cannot name the functions;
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
//! **A walk taken up later** (`log.rs`, `Later`) logs in the bodies it
//! stood in, not in those in work where it is taken up: `Later` holds
//! the innermost body and entry of a label it stood in (`Stood`), each
//! body and entry names the one it was begun inside, and the walk taken
//! up stands in that chain again (`stand_where`). A mention is then of the
//! definition whose body the walk stood in, and an argument is read
//! against that body's parameters, later where it stood inside a join
//! point. A join point or a label whose body or entry ended since stands
//! again, ended: its calls were held against its list, or its parameters
//! given what its calls gave, where it ended, so a call of it from the walk
//! is refused (`join_called`), never lost.
//!
//! Time: for a mention O(1); for a call O(its arguments, and for each
//! the depth of the piece it is); to check a call O(the shorter list).
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

pub mod holds;

use crate::forms::call::Callee;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_count::for_rules::CountingForRules;
use luminus_terms::{Declaration, Giving, Measure, Member, Read};
use luminus_work::for_rules::WorkForRules;

use crate::kernel::layer::Typing;
use crate::value::{Arguments, Elimination, Global, Local, Neutral, Value};
use luminus_work::layer::Nesting;
use luminus_work::run::Spot;
use luminus_work::run::{Refusal, Wrong};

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
    /// A wait (`Known::Waited`) made of the parameter of that position,
    /// over signals that name no parameter: what a turn that waits gives
    /// at the `Obligations` it carries (`join.rs`).
    Waited(u32),
    /// What a turn that made progress gives (`Known::Progressed`) at the
    /// parameter of that position, an `Effects` whose trace at the head of
    /// the turn is the one `progressed` was given: what a turn of a server
    /// loop gives at the `Effects` it carries (`join.rs`).
    Progressed(u32),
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
pub enum Argument {
    Read(Passed),
    Later(Value),
}

/// A mention that is the function of a call: the mention, where the
/// parameters it is read against are in `Recursion::parameters`, the
/// arguments, and where the call is compiled each argument of an
/// instance binder of the callee, by its position.
type MentionCall = (usize, usize, Box<[Argument]>, Instances);

/// The argument of each instance binder of a callee, by its position.
pub type Instances = Box<[(u32, Value)]>;

/// What a body in work is the body of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Body {
    /// A definition of the block in work.
    Member(Member),
    /// A join point of a sequence (`join.rs`): its name, which a call of
    /// it is through.
    Join(Local),
}

/// A body in work.
#[derive(Clone)]
pub struct Caller {
    body: Body,
    /// Where its parameters are, in `Recursion::parameters`.
    parameters: usize,
    /// Its number among the bodies begun, which the function it awaits
    /// is given (`AwaitedBody`).
    serial: u64,
    /// For a join point, the arguments of each call of it.
    calls: Vec<Box<[Argument]>>,
    /// Whether its walk ended: it stands again only around a walk taken
    /// up that stood inside it (`Stood`), whose mentions are its own and
    /// whose call of it no check reads, since its calls were held against
    /// its list where it ended.
    ended: bool,
}

/// A body begun, by its serial (`Recursion::begun_bodies`): what it is
/// the body of, where its parameters were last, and the body it was
/// begun inside.
#[derive(Clone, Copy)]
pub struct BodyBegun {
    body: Body,
    parameters: usize,
    around: Option<u64>,
}

/// The entry of a label in work: the label, the arguments of each call
/// of it there, its number among the entries begun, and whether it ended
/// and stands again only around a walk taken up that stood inside it,
/// whose call of the label is refused: its parameters were given what
/// the calls of the entry gave them where it ended (`label_entered`).
#[derive(Clone)]
struct LabelEntry {
    label: Local,
    calls: Vec<LabelCall>,
    serial: u32,
    ended: bool,
}

/// Where a part stood that a driver walks later (`log.rs`, `Later`):
/// the innermost body and the innermost entry of a label in work there,
/// each by its serial. The walk taken up stands in those again, whatever
/// is in work where it is taken up (`Check::stand_where`), so what it
/// logs is of the body it stood in by construction.
#[derive(Clone, Copy, Debug)]
pub struct Stood {
    body: Option<u64>,
    label: Option<u32>,
}

/// What a walk taken up set aside to stand where it stood
/// (`Check::stand_where`), given back when it is done
/// (`Check::stand_back`).
pub struct SetAside {
    /// How many bodies in work around it were in work where it stood.
    bodies: usize,
    /// The bodies begun since it stood, around where it is taken up.
    above: Vec<Caller>,
    labels: usize,
    labels_above: Vec<LabelEntry>,
    callee: Option<usize>,
}

/// The function a body in work is, before its rule starts: the one
/// function whose binders are the parameters the calls of that body are
/// read against. The bracket or the step that begins the body makes it
/// (`Check::definition_body`, `DeclaringJoin::answer`), and the rule of
/// a function is given it (`Check::function`): a function that is not
/// given it, as one written back or one walked in a type, is no body.
/// It is moved into the one rule that takes it, so no second function
/// claims the body. The rule refuses it where its body is not the
/// innermost in work (`function_of_caller`, `Wrong::Malformed`): it is a
/// value, which a driver can hold past the end of its body or give
/// inside the body of a join point or of a member written inside, and
/// no type says which body is innermost where a rule starts.
#[must_use]
#[derive(Debug)]
pub struct AwaitedBody {
    pub(crate) serial: u64,
}

/// The declared type of the member whose body is in work, a function
/// type as written, before its rule starts: its binders are the
/// parameters the calls in it are read against, at the positions of
/// those of the body. `Check::definition_body` makes it, and the rule of
/// that one function type is given it (`Check::function_type`): a
/// function type that is not given it, as one inside that type, is no
/// signature. It is refused where its body is not the innermost in work,
/// as `AwaitedBody` is (`signature_of_caller`).
#[must_use]
#[derive(Debug)]
pub struct AwaitedSignature {
    pub(crate) serial: u64,
}

/// The arguments of a call of a label, in the order of its parameters.
type LabelCall = Box<[Value]>;

pub struct Recursion {
    pub(crate) callers: Vec<Caller>,
    /// How many bodies were begun: the serial of the next.
    pub(crate) begun: u64,
    /// Each body begun since the mentions were last taken, by its serial
    /// less `bodies_from`, for a walk taken up to stand in again.
    pub(crate) begun_bodies: Vec<BodyBegun>,
    pub(crate) bodies_from: u64,
    /// Each entry of a label begun since the mentions were last taken,
    /// by its serial: the label, and the entry it was begun inside.
    pub(crate) begun_labels: Vec<(Local, Option<u32>)>,
    /// The binders of each body begun since the mentions were last
    /// taken, which what an argument is is read against.
    pub(crate) parameters: Vec<Vec<Local>>,
    pub(crate) mentions: Vec<CycleMention>,
    pub(crate) calls: Vec<MentionCall>,
    /// The mention typed last, which the call typed next may be of.
    pub(crate) callee: Option<usize>,
    /// Each place a body holds what may not end, with its definition
    /// (`holds.rs`), once for each such part.
    pub(crate) not_ending: Vec<(Member, luminus_terms::Holds)>,
    /// What a body held of a definition whose places were not stated
    /// yet, for the run that writes the block to answer (`holds.rs`).
    pub(crate) asked: Vec<crate::kernel::termination::holds::HoldsQuestion>,
    /// What the branches of the `match`es in work hold that may not end,
    /// innermost last: the value of a `match` holds what each holds.
    pub(crate) branch_held: Vec<crate::kernel::termination::holds::Holding>,
    /// What parts walked later will hold, taken before the walks gave
    /// them (`holds.rs`, `Pending`).
    pub(crate) pending_taken: Vec<crate::kernel::termination::holds::PendingTaken>,
    /// What each part a walk taken up later gave holds, by the unknown
    /// that stood for it: a holding of that unknown taken later is taken
    /// at once.
    pub(crate) walks_gave: Vec<(
        luminus_terms::Unknown,
        Option<Box<crate::kernel::termination::holds::Holding>>,
    )>,
    /// Each unknown that stands for a part whose walk waits
    /// (`Check::walk_waits`), in the order made: its walk gives the part
    /// before the block ends (`walks_gave`), or the block is refused,
    /// since what the part holds was taken as pending.
    pub(crate) walks_waiting: Vec<luminus_terms::Unknown>,
    /// Each label whose entry is walked, innermost last.
    labels: Vec<LabelEntry>,
    /// How many mentions of members of the block in work a value
    /// written back wrote (`quote.rs`): no rule wrote those, so whoever
    /// hands such a value to a rule has it read (`Check::written_back`).
    pub(crate) own_written: u64,
    /// Each parameter of a label or of a join point, with what each call
    /// of it gave it: what it is of the binders of a body is the least of
    /// those.
    pub(crate) stands_for: Vec<(Local, Vec<Value>)>,
    /// Each join point whose function was walked, with its binders: a
    /// call of it after gives each binder a value it stands for.
    pub(crate) joins_walked: Vec<(Local, Vec<Local>)>,
    /// The member whose body the rules began first in the statement in
    /// work (`body_begins`): the end of the statement reads it, and no
    /// attempt takes it back.
    pub(crate) first_body: Option<Member>,
    /// The callee of each erased call that was an unknown where the call
    /// ended (`call.rs`, `Callee::ErasedUnknown`), which `held` may fill:
    /// asked where the open entries of the statement are filled
    /// (`take_mentions`).
    pub(crate) held_owed: Vec<Value>,
}

/// What `Recursion::mark` keeps, to come back to.
pub struct RecursionMark {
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
    pub fn new() -> Self {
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

    /// The state to come back to (`Check::checkpoint`): what is logged
    /// by its length, and the rest by a copy.
    pub fn mark(&self) -> RecursionMark {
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

    pub fn back(&mut self, mark: RecursionMark) {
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

impl<'s> Typing<'s> {
    /// The body in work ends: it is in work no more, and where its
    /// parameters were last stays for a walk taken up that stood in it.
    pub(crate) fn body_ends(&mut self) -> Option<Caller> {
        let recursion = &mut self.recursion;
        let caller = recursion.callers.pop()?;
        if let Some(begun) = caller
            .serial
            .checked_sub(recursion.bodies_from)
            .and_then(|at| recursion.begun_bodies.get_mut(at as usize))
        {
            begun.parameters = caller.parameters;
        }
        Some(caller)
    }

    pub(crate) fn body_begins(&mut self, body: Body) -> AwaitedBody {
        // The member whose body the rules begin first in a statement is
        // the one its logs are kept under (`ends.rs`).
        if let (true, Body::Member(member)) = (self.recursion.callers.is_empty(), body) {
            self.recursion.first_body.get_or_insert(member);
        }
        let recursion = &mut self.recursion;
        recursion.parameters.push(Vec::new());
        let serial = recursion.begun;
        recursion.begun += 1;
        let parameters = recursion.parameters.len() - 1;
        recursion.begun_bodies.push(BodyBegun {
            body,
            parameters,
            around: recursion.callers.last().map(|caller| caller.serial),
        });
        recursion.callers.push(Caller {
            body,
            parameters,
            serial,
            calls: Vec::new(),
            ended: false,
        });
        AwaitedBody { serial }
    }

    /// Where a part stands that a driver walks later: the innermost body
    /// and entry of a label in work. O(1).
    pub(crate) fn stood(&self) -> Stood {
        Stood {
            body: self.recursion.callers.last().map(|caller| caller.serial),
            label: self.recursion.labels.last().map(|entry| entry.serial),
        }
    }

    /// Stands a walk taken up in the bodies and the entries of labels it
    /// stood in (`Stood`): those begun since, around where it is taken
    /// up, are set aside, and one that ended since stands again, ended.
    /// So a mention the walk logs is of the definition whose body it
    /// stood in, an argument is read against that body's parameters, and
    /// a call of a join point or a label whose check was made without
    /// it is refused (`join_called`). The call a mention may be of is the
    /// walk's own. O(the bodies and entries around both places).
    ///
    /// # Errors
    ///
    /// `Malformed` where it stood in a body of a statement that ended.
    pub(crate) fn stand_where(&mut self, stood: Stood) -> Result<SetAside, Wrong> {
        let recursion = &mut self.recursion;
        let mut bodies = Vec::new();
        let mut at = stood.body;
        while let Some(serial) = at {
            let begun = serial
                .checked_sub(recursion.bodies_from)
                .and_then(|index| recursion.begun_bodies.get(index as usize))
                .ok_or(Wrong::malformed())?;
            bodies.push((serial, *begun));
            at = begun.around;
        }
        bodies.reverse();
        let mut entries = Vec::new();
        let mut at = stood.label;
        while let Some(serial) = at {
            let (label, around) = *recursion
                .begun_labels
                .get(serial as usize)
                .ok_or(Wrong::malformed())?;
            entries.push((serial, label));
            at = around;
        }
        entries.reverse();
        let live = recursion
            .callers
            .iter()
            .zip(&bodies)
            .take_while(|(caller, (serial, _))| caller.serial == *serial)
            .count();
        let above = recursion.callers.split_off(live);
        for &(serial, begun) in &bodies[live..] {
            recursion.callers.push(Caller {
                body: begun.body,
                parameters: begun.parameters,
                serial,
                calls: Vec::new(),
                ended: true,
            });
        }
        let labels = recursion
            .labels
            .iter()
            .zip(&entries)
            .take_while(|(entry, (serial, _))| entry.serial == *serial)
            .count();
        let labels_above = recursion.labels.split_off(labels);
        for &(serial, label) in &entries[labels..] {
            recursion.labels.push(LabelEntry {
                label,
                calls: Vec::new(),
                serial,
                ended: true,
            });
        }
        Ok(SetAside {
            bodies: live,
            above,
            labels,
            labels_above,
            callee: recursion.callee.take(),
        })
    }

    /// Gives back what `stand_where` set aside, once the walk taken up is
    /// done: what ended stands no more.
    pub(crate) fn stand_back(&mut self, aside: SetAside) {
        let SetAside {
            bodies,
            above,
            labels,
            labels_above,
            callee,
        } = aside;
        let recursion = &mut self.recursion;
        recursion.callers.truncate(bodies);
        recursion.callers.extend(above);
        recursion.labels.truncate(labels);
        recursion.labels.extend(labels_above);
        recursion.callee = callee;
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
            Some(caller) if matches!(caller.body, Body::Join(_)) && !caller.ended => caller,
            _ => return Err(Wrong::malformed()),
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
                ..
            }) = self.body_ends()
                && calls.is_empty()
            {
                self.recursion
                    .joins_walked
                    .push((local, parameters.clone()));
            }
        }
        calls
            .iter()
            .map(|arguments| self.read_later(arguments, &parameters))
            .collect()
    }

    /// What each argument is, those left to be read read now.
    pub(crate) fn read_later(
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

    /// The function whose rule starts is the body `awaited`, which must
    /// be the body in work. The answer says what that body is: of a
    /// definition, or of a join point, whose function is counted as one
    /// (`log.rs`).
    pub(crate) fn function_of_caller(&mut self, awaited: AwaitedBody) -> Result<bool, Wrong> {
        let caller = match self.recursion.callers.last_mut() {
            Some(caller) if caller.serial == awaited.serial => caller,
            _ => return Err(Wrong::malformed()),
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
            _ => return Err(Wrong::malformed()),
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
    pub(crate) fn parameter_of_caller(&mut self, local: Local) {
        if let Some(caller) = self.recursion.callers.last() {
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
        if self.state().block_of(global).is_some()
            || self.state().whole(self.work(), global.member())
        {
            return;
        }
        // A `type` declared ahead, before its statement, is no
        // definition: the block holds it as the former it becomes.
        if !match self
            .state()
            .declaration(self.work(), global)
            .map(Declaration::giving)
        {
            Some(Giving::Body) => true,
            Some(Giving::External | Giving::StaticCell | Giving::Data) | None => false,
        } || self
            .work()
            .declaration(global.member())
            .and_then(Declaration::former)
            .is_some()
        {
            return;
        }
        self.recursion.callee = Some(self.recursion.mentions.len());
        self.recursion.mentions.push(CycleMention {
            caller,
            callee: global.member(),
            place: self.count_place(),
            call: None,
            handed: Box::default(),
        });
    }

    /// The mention the function of a call is, where it was logged: the
    /// function is the definition alone, mentioned last.
    /// An erased callee not known yet was walked as no mention of a
    /// member, and a member of the cycle can fill it only through a term
    /// that names it, which is logged where it is written (`solve_to`):
    /// a mention there is no call, and the cycle refuses it, so no call
    /// of the cycle goes unseen.
    pub(crate) fn callee_in_cycle(&mut self, callee: Callee) -> Result<Option<usize>, Wrong> {
        let Some(mention) = self.recursion.callee.take() else {
            return Ok(None);
        };
        let callee = match callee {
            Callee::Known(callee) => callee,
            Callee::ErasedUnknown => return Ok(None),
        };
        let Some(neutral) = callee.neutral() else {
            return Ok(None);
        };
        let node = self.state().region()[neutral];
        let (Some(definition), None, None) =
            (node.head().definition(), node.of(), node.elimination())
        else {
            return Ok(None);
        };
        let global = definition.global();
        let of_mention = self.state().block_of(global).is_none()
            && self.recursion.mentions[mention].callee == global.member();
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
        let (_, parameters) = self.member_in_work().ok_or(Wrong::malformed())?;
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
                        .state()
                        .region()
                        .argument(arguments, position as u32)
                        .ok_or(Wrong::malformed())?;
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
    pub(crate) fn jumps_to(&self, callee: Callee) -> bool {
        match callee {
            Callee::Known(callee) => {
                matches!(callee.local(), Some(local) if self.recursion.labels.iter().any(|entry| entry.label == local))
            }
            // A label is a local, never an unknown.
            Callee::ErasedUnknown => false,
        }
    }

    pub(crate) fn label_entry_begins(&mut self, label: Local) {
        let recursion = &mut self.recursion;
        let serial = recursion.begun_labels.len() as u32;
        let around = recursion.labels.last().map(|entry| entry.serial);
        recursion.begun_labels.push((label, around));
        recursion.labels.push(LabelEntry {
            label,
            calls: Vec::new(),
            serial,
            ended: false,
        });
    }

    /// The entry of the label walked last ends: each of its parameters,
    /// in order, stands for what the calls of the entry gave it. A label
    /// is called nowhere else, so that is every value it takes.
    pub(crate) fn label_entered(&mut self, parameters: &[Local]) {
        let Some(LabelEntry { calls, .. }) = self.recursion.labels.pop() else {
            return;
        };
        for (position, &local) in parameters.iter().enumerate() {
            let given = calls
                .iter()
                .filter_map(|arguments| arguments.get(position).copied())
                .collect();
            self.recursion.stands_for.push((local, given));
        }
    }

    /// A call whose function is a join point in work, kept with it; or a
    /// label whose entry is walked, whose arguments are kept for its
    /// parameters.
    pub(crate) fn join_called(
        &mut self,
        callee: luminus_conversion::weak_head::Settled<luminus_conversion::weak_head::Forced>,
        arguments: Arguments,
    ) -> Result<(), Wrong> {
        let Some(local) = callee.local() else {
            return Ok(());
        };
        if let Some(at) = self
            .recursion
            .labels
            .iter()
            .rposition(|entry| entry.label == local)
        {
            if self.recursion.labels[at].ended {
                return Err(Wrong::Recursion);
            }
            let given = (0..arguments.count())
                .map(|position| {
                    self.state()
                        .region()
                        .argument(arguments, position)
                        .ok_or(Wrong::malformed())
                })
                .collect::<Result<Box<[_]>, _>>()?;
            self.recursion.labels[at].calls.push(given);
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
                        .state()
                        .region()
                        .argument(arguments, position as u32)
                        .ok_or(Wrong::malformed())?;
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
        if self.recursion.callers[at].ended {
            return Err(Wrong::Recursion);
        }
        let parameters = self.recursion.callers[at].parameters;
        let arguments = self.arguments_of(arguments, parameters)?;
        self.recursion.callers[at].calls.push(arguments);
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
        (0..arguments.count())
            .map(|position| {
                let value = self
                    .state()
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())?;
                let forced = self.evaluating(|machine, work| machine.force(work, value))?;
                Ok(if self.state().flexible(forced).is_some() {
                    Argument::Later(value)
                } else {
                    Argument::Read(self.passed(value, &parameters)?)
                })
            })
            .collect()
    }

    /// What a value is of `parameters`. O(the depth of the piece).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    pub(crate) fn passed(
        &mut self,
        mut value: Value,
        parameters: &[Local],
    ) -> Result<Passed, Wrong> {
        // Whether the value is below what the walk stands at, and
        // whether it is so only if what the walk stands at is a piece:
        // it was reached by applying it.
        let (mut strict, mut applied) = (false, false);
        loop {
            self.state_mut().step()?;
            value = self.evaluating(|machine, work| machine.force(work, value))?;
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
                    if let Some(from) = self.state().region()[local].origin().taken_from() {
                        (strict, applied) = (true, false);
                        value = from;
                    } else if let Some(bound) = self.state_mut().opened_local(local) {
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
                            (_, true, _) | (Passed::Other, _, _) => Passed::Other,
                            (Passed::Same(position) | Passed::Piece(position), false, true) => {
                                Passed::Piece(position)
                            }
                            (Passed::Waited(_) | Passed::Progressed(_), false, true) => {
                                Passed::Other
                            }
                            (passed, false, false) => passed,
                        });
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Neutral(neutral) => {
                    if let Some(opened) =
                        self.evaluating(|machine, work| machine.unfolded(work, neutral))?
                    {
                        value = opened;
                    } else if let Some(cast) = self.cast_of(neutral) {
                        // A turn of a server loop gives its `Effects` cast
                        // as a path gives a token of its head: what
                        // `progressed` says of the trace holds of the
                        // value cast. Nothing else is read through a cast.
                        return self.progressed_cast(cast, parameters);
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
                    let read = self.weak_head(value)?.as_it_stands();
                    return match self
                        .known_member_of(read)?
                        .map(|(known, _, given)| (known, given))
                    {
                        Some((luminus_terms::Known::Waited { .. }, _)) => {
                            self.waited_of(value, parameters)
                        }
                        Some((luminus_terms::Known::Progressed, arguments)) => {
                            self.progressed_of(&arguments, parameters)
                        }
                        _ => Ok(Passed::Other),
                    };
                }
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(Passed::Other),
            }
        }
    }

    /// What a value applied to the known `waited` is of `parameters`:
    /// `Waited` where its `Obligations` is a parameter itself and its
    /// signals, its first argument, mention none of them, so the loop
    /// waits on a set it named at its entry; `Other` for any other value.
    /// O(the binders of `waited` and the walk of the signals).
    // tidy(as_it_stands): the declared type of the member `known_member` found, read where the open
    // entries of the statement are filled (`take_mentions`) and the reading cannot wait: a member
    // that plays a role is declared before it is mentioned
    fn waited_of(&mut self, value: Value, parameters: &[Local]) -> Result<Passed, Wrong> {
        let read = self.weak_head(value)?.as_it_stands();
        let Some((luminus_terms::Known::Waited { .. }, global, arguments)) =
            self.known_member_of(read)?
        else {
            return Ok(Passed::Other);
        };
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(Passed::Other);
        };
        let mut telescope = self.telescope_of(closure)?;
        let mut obligations = None;
        while telescope.given() < telescope.count() {
            let position = telescope.given() as usize;
            let binder = self.parameter(&telescope)?;
            let read = self.weak_head(binder)?.as_it_stands();
            if let Some((luminus_terms::Known::Obligations { .. }, _, _)) =
                self.known_member_of(read)?
            {
                obligations = Some(position);
                break;
            }
            let argument = *arguments.get(position).ok_or(Wrong::malformed())?;
            self.give(&mut telescope, argument)?;
        }
        let (Some(obligations), Some(&signals)) = (obligations, arguments.first()) else {
            return Ok(Passed::Other);
        };
        let given = *arguments.get(obligations).ok_or(Wrong::malformed())?;
        let Passed::Same(position) = self.nested(|check| check.passed(given, parameters))? else {
            return Ok(Passed::Other);
        };
        let mut sought = |met: luminus_conversion::mentions::Met| matches!(met, luminus_conversion::mentions::Met::Local(local) if parameters.contains(&local));
        let mut walk = luminus_conversion::mentions::Walk::new(&mut sought);
        if self.mentions(&mut walk, signals, false)? != luminus_conversion::mentions::Mentions::No {
            return Ok(Passed::Other);
        }
        Ok(Passed::Waited(position))
    }

    /// What the known `progressed` applied to `arguments` is of
    /// `parameters`: `Progressed` of the first parameter of a type of the
    /// known `Effects` whose trace converts with its first argument, the
    /// trace at the head of the turn; `Other` where none does. The type of
    /// `progressed` says that the `Effects` it gives back has that trace
    /// with what the turn did in front, and that the turn made progress.
    /// O(the parameters, and a conversion for each `Effects`).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    fn progressed_of(
        &mut self,
        arguments: &[Value],
        parameters: &[Local],
    ) -> Result<Passed, Wrong> {
        let Some(&done) = arguments.first() else {
            return Ok(Passed::Other);
        };
        for (position, &parameter) in parameters.iter().enumerate() {
            let type_ = self.local_type(parameter);
            let read = self.weak_head(type_)?.as_it_stands();
            let Some((luminus_terms::Known::Effects, _, given)) = self.known_member_of(read)?
            else {
                continue;
            };
            let [trace] = given[..] else {
                continue;
            };
            if self.converts_as_it_stands(done, trace)? {
                return Ok(Passed::Progressed(position as u32));
            }
        }
        Ok(Passed::Other)
    }

    /// The value a cast with nothing applied to it sees at another type.
    fn cast_of(&self, neutral: Neutral) -> Option<Value> {
        let node = self.state().region()[neutral];
        let (Some(cast), None, None) = (node.head().cast(), node.of(), node.elimination()) else {
            return None;
        };
        Some(self.state().region()[cast].value())
    }

    /// What a value under casts is of `parameters` where it is the known
    /// `progressed` applied (`progressed_of`); `Other` for any other.
    /// O(the casts, and `progressed_of`).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    fn progressed_cast(&mut self, mut value: Value, parameters: &[Local]) -> Result<Passed, Wrong> {
        loop {
            self.state_mut().step()?;
            value = self.evaluating(|machine, work| machine.force(work, value))?;
            match value {
                Value::Neutral(neutral) => match self.cast_of(neutral) {
                    Some(cast) => value = cast,
                    None => return Ok(Passed::Other),
                },
                Value::Rigid(_) => {
                    let read = self.weak_head(value)?.as_it_stands();
                    return match self
                        .known_member_of(read)?
                        .map(|(known, _, given)| (known, given))
                    {
                        Some((luminus_terms::Known::Progressed, arguments)) => {
                            self.progressed_of(&arguments, parameters)
                        }
                        _ => Ok(Passed::Other),
                    };
                }
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(Passed::Other),
            }
        }
    }

    /// The variable a value that waits is made of by projections and
    /// applications alone, and whether the first of them is a
    /// projection. O(the eliminations).
    // tidy(decides spine_step): the variable a piece is made of, the head of its spine
    fn made_of(&self, neutral: Neutral) -> Option<(Local, bool)> {
        let local = self.state().region().piece_of(Value::Neutral(neutral))?;
        let mut at = neutral;
        while let Some(of) = self.state().region()[at].of() {
            at = of;
        }
        let projected = self.state().region()[at]
            .elimination()
            .and_then(Elimination::projection)
            .is_some();
        Some((local, projected))
    }
}

/// Whether a call of a join point is a turn that waits: it gives, at a
/// binder, a wait made of that binder (`Passed::Waited`; `join.rs`).
/// O(its arguments).
#[must_use]
pub fn waits(passed: &[Passed]) -> bool {
    passed
        .iter()
        .enumerate()
        .any(|(at, passed)| *passed == Passed::Waited(at as u32))
}

/// Whether a call of a join point is a turn of a server loop: it gives,
/// at a binder of an `Effects`, what `progressed` gives of the trace that
/// binder has at the head of the turn (`Passed::Progressed`; `join.rs`).
/// O(its arguments).
#[must_use]
pub fn progresses(passed: &[Passed]) -> bool {
    passed
        .iter()
        .enumerate()
        .any(|(at, passed)| *passed == Passed::Progressed(at as u32))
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

impl<'s> Typing<'s> {
    /// The mentions logged since they were last taken, in the order
    /// typed. No body is in work after.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong> {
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
        // An erased callee that was not known where its call ended is read
        // now: `held` stands only on a value in hand, which the call did
        // not ask of its argument, and no program names `held` (it is not
        // public, LUS1004), so one filled with it is a fault of the rules.
        for function in std::mem::take(&mut self.recursion.held_owed) {
            let callee = match self.settled_forced(function) {
                Ok(callee) => callee,
                // Still open: the statement says what nothing filled.
                Err(Refusal::Stuck(_)) => continue,
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            };
            if let Some(rigid) = callee.member_applied(self.state().region())
                && self.known_name(rigid.global()) == Some(luminus_terms::Known::Held)
            {
                return Err(Wrong::HeldThroughUnknown);
            }
        }
        self.recursion.parameters.clear();
        self.recursion.stands_for.clear();
        self.recursion.joins_walked.clear();
        self.recursion.begun_bodies.clear();
        self.recursion.bodies_from = self.recursion.begun;
        self.recursion.begun_labels.clear();
        Ok(std::mem::take(&mut self.recursion.mentions))
    }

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
    pub(crate) fn take_logged_of(&mut self, member: Member) -> Result<Logged, Wrong> {
        let recursion = &mut self.recursion;
        let calls = std::mem::take(&mut recursion.calls);
        let (own, others): (Vec<MentionCall>, Vec<MentionCall>) = calls
            .into_iter()
            .partition(|call| recursion.mentions[call.0].caller == member);
        recursion.calls = others;
        for (mention, parameters, arguments, instances) in own {
            let parameters = self.recursion.parameters[parameters].clone();
            let passed = self.read_later(&arguments, &parameters)?;
            self.recursion.mentions[mention].call = Some(passed);
            self.recursion.mentions[mention].handed = self.handed(&instances, &parameters)?;
        }
        // The mentions left keep their order, and each call left the
        // index of its mention among them.
        let recursion = &mut self.recursion;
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

    /// The places the bodies held what may not end, each with its
    /// definition, since they were last taken.
    pub(crate) fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        std::mem::take(&mut self.recursion.not_ending)
    }

    /// What the bodies held of definitions whose places were not stated
    /// yet, since they were last taken.
    pub(crate) fn take_asked(&mut self) -> Vec<crate::kernel::termination::holds::HoldsQuestion> {
        std::mem::take(&mut self.recursion.asked)
    }
}

impl<'s> Typing<'s> {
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
            let mut itself = self.evaluating(|machine, work| machine.force(work, value))?;
            while let Some(local) = itself.as_it_stands().local()
                && let Some(bound) = self.state_mut().opened_local(local)
            {
                itself = self.evaluating(|machine, work| machine.force(work, bound))?;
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
                    grows: !matches!(itself.as_it_stands().local(), Some(named) if named == local),
                });
            }
        }
        Ok(handed.into())
    }
}
