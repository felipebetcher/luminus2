//! Where a walk stands among the bodies in work: a body begun and ended,
//! a walk taken up later standing where it stood (`stand_where`), the
//! join points and the labels a body enters, and each mention and call
//! of a definition of a cycle not whole yet, logged with the body in work.
//!
//! Time: O(1) for a mention; for a call O(its arguments); O(the chain of
//! bodies a walk stood in) to stand where it stood.

use crate::forms::call::Callee;
use crate::kernel::layer::Typing;
use crate::kernel::termination::arguments::Passed;
use crate::kernel::termination::recursion::Argument;
use crate::kernel::termination::recursion::CycleMention;
use crate::kernel::termination::recursion::Instances;
use crate::kernel::termination::recursion::LabelCall;
use crate::value::{Arguments, Global, Local, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_use_count::layer::{HoldsCountKept, ReadsCountKept};
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_structures::Part;
use luminus_terms::{Declaration, Giving, Member, Read};

/// What a body in work is the body of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::kernel) enum Body {
    /// A definition of the block in work.
    Member(Member),
    /// A join point of a sequence (`join.rs`): its name, which a call of
    /// it is through.
    Join(Local),
}

/// A body in work.
#[derive(Clone)]
pub(in crate::kernel) struct Caller {
    body: Body,
    /// Where its parameters are, in `Bodies::parameters`.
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

/// A body begun, by its serial (`Bodies::begun_bodies`): what it is
/// the body of, where its parameters were last, and the body it was
/// begun inside.
#[derive(Clone, Copy)]
pub(super) struct BodyBegun {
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
pub(super) struct LabelEntry {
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
pub(in crate::kernel) struct Stood {
    body: Option<u64>,
    label: Option<u32>,
}

/// What a walk taken up set aside to stand where it stood
/// (`Check::stand_where`), given back when it is done
/// (`Check::stand_back`).
pub(in crate::kernel) struct SetAside {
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
    pub(in crate::kernel) serial: u64,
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
    pub(in crate::kernel) serial: u64,
}

impl<'s> Typing<'_, 's> {
    /// Where a part stands that a driver walks later: the innermost body
    /// and entry of a label in work. O(1).
    pub(in crate::kernel) fn stood(&self) -> Stood {
        Stood {
            body: self
                .kept
                .bodies()
                .callers
                .last()
                .map(|caller| caller.serial),
            label: self.kept.bodies().labels.last().map(|entry| entry.serial),
        }
    }

    /// What each argument of each call of the join point in work in its
    /// function is, of its binders; `ends` says its function is walked,
    /// and it is in work no more.
    pub(crate) fn join_body_calls(&mut self, ends: bool) -> Result<Vec<Box<[Passed]>>, Wrong> {
        let caller = match self.kept.bodies().callers.last() {
            Some(caller) if matches!(caller.body, Body::Join(_)) && !caller.ended => caller,
            _ => return Err(Wrong::malformed()),
        };
        let (parameters, calls) = (
            self.kept.bodies().parameters[caller.parameters].clone(),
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
            }) = self.kept.bodies_mut().body_ends()
                && calls.is_empty()
            {
                self.kept
                    .bodies_mut()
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
    pub(super) fn read_later(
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

    /// Says that what may not end stands here, in the body in work, and
    /// holds no field of a value: its definition may not end, and it is
    /// refused where nothing runs.
    pub(crate) fn may_not_end(&mut self) {
        if let Some((member, _)) = self.kept.bodies().member_in_work() {
            self.kept.recursion_mut().may_not_end(
                member,
                luminus_terms::Holds {
                    at: Box::default(),
                    through: None,
                },
            );
        }
        self.count_kept_mut().may_not_end_here();
    }

    /// Says that a field was bound out of a value: it is a piece of
    /// what that value is.
    /// The rule of a mention, for a definition of the block in work
    /// mentioned in a body: where its cycle is not whole, the mention is
    /// logged.
    pub(in crate::kernel) fn mention_in_cycle(&mut self, global: Global) {
        let Some((caller, _)) = self.kept.bodies().member_in_work() else {
            return;
        };
        if self.machine.block_of(global).is_some()
            || self.machine.whole(self.writer, global.member())
        {
            return;
        }
        // A `type` declared ahead, before its statement, is no
        // definition: the block holds it as the former it becomes.
        if !match self
            .machine
            .declaration(self.writer, global)
            .map(Declaration::giving)
        {
            Some(Giving::Body) => true,
            Some(Giving::External | Giving::StaticCell | Giving::Data) | None => false,
        } || self
            .writer
            .declaration(global.member())
            .and_then(Declaration::former)
            .is_some()
        {
            return;
        }
        let mention = CycleMention {
            caller,
            callee: global.member(),
            place: self.count_kept().count_place(),
            call: None,
            handed: Box::default(),
        };
        let at = self.kept.recursion_mut().log_mention(mention);
        self.kept.bodies_mut().callee = Some(at);
    }

    /// The mention the function of a call is, where it was logged: the
    /// function is the definition alone, mentioned last.
    /// An erased callee not known yet was walked as no mention of a
    /// member, and a member of the cycle can fill it only through a term
    /// that names it, which is logged where it is written (`solve_to`):
    /// a mention there is no call, and the cycle refuses it, so no call
    /// of the cycle goes unseen.
    pub(crate) fn callee_in_cycle(&mut self, callee: Callee) -> Result<Option<usize>, Wrong> {
        let Some(mention) = self.kept.bodies_mut().callee.take() else {
            return Ok(None);
        };
        let callee = match callee {
            Callee::Known(callee) => callee,
            Callee::ErasedUnknown => return Ok(None),
        };
        let Some(neutral) = callee.neutral() else {
            return Ok(None);
        };
        let node = self.machine.region()[neutral];
        let (Some(definition), None, None) =
            (node.head().definition(), node.of(), node.elimination())
        else {
            return Ok(None);
        };
        let global = definition.global();
        let of_mention = self.machine.block_of(global).is_none()
            && self.kept.recursion().mentioned(mention) == global.member();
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
        let (_, parameters) = self
            .kept
            .bodies()
            .member_in_work()
            .ok_or(Wrong::malformed())?;
        let mut read = self.arguments_of(arguments, parameters)?;
        // Inside the function of a join point, an argument read as no
        // piece may be one of a binder of the join point, which the calls
        // of it, written after, give what it stands for: it is read
        // again when the mentions are taken.
        let in_join = self
            .kept
            .bodies()
            .callers
            .iter()
            .any(|caller| matches!(caller.body, Body::Join(_)));
        if in_join {
            for (position, argument) in read.iter_mut().enumerate() {
                if matches!(argument, Argument::Read(Passed::Other)) {
                    let value = self
                        .machine
                        .region()
                        .argument(arguments, position as u32)
                        .ok_or(Wrong::malformed())?;
                    *argument = Argument::Later(value);
                }
            }
        }
        let arguments = read;
        self.kept
            .recursion_mut()
            .log_call((mention, parameters, arguments, instances));
        Ok(())
    }

    /// A call whose function is a join point in work, kept with it; or a
    /// label whose entry is walked, whose arguments are kept for its
    /// parameters.
    pub(crate) fn join_called(
        &mut self,
        callee: luminus_rules_conversion::weak_head::Settled<
            luminus_rules_conversion::weak_head::Forced,
        >,
        arguments: Arguments,
    ) -> Result<(), Wrong> {
        let Some(local) = callee.local() else {
            return Ok(());
        };
        if let Some(at) = self
            .kept
            .bodies()
            .labels
            .iter()
            .rposition(|entry| entry.label == local)
        {
            if self.kept.bodies().labels[at].ended {
                return Err(Wrong::Recursion);
            }
            let given = (0..arguments.count())
                .map(|position| {
                    self.machine
                        .region()
                        .argument(arguments, position)
                        .ok_or(Wrong::malformed())
                })
                .collect::<Result<Box<[_]>, _>>()?;
            self.kept.bodies_mut().labels[at].calls.push(given);
            return Ok(());
        }
        let Some(at) = self
            .kept
            .bodies()
            .callers
            .iter()
            .rposition(|caller| caller.body == Body::Join(local))
        else {
            // A join point whose function was walked: each binder stands
            // for what the call gives it, among what the others gave.
            if let Some(walked) = self
                .kept
                .bodies()
                .joins_walked
                .iter()
                .rposition(|(join, _)| *join == local)
            {
                let binders = self.kept.bodies().joins_walked[walked].1.clone();
                for (position, binder) in binders.into_iter().enumerate() {
                    let given = self
                        .machine
                        .region()
                        .argument(arguments, position as u32)
                        .ok_or(Wrong::malformed())?;
                    match self
                        .kept
                        .bodies_mut()
                        .stands_for
                        .iter_mut()
                        .rfind(|(parameter, _)| *parameter == binder)
                    {
                        Some((_, values)) => values.push(given),
                        None => self
                            .kept
                            .bodies_mut()
                            .stands_for
                            .push((binder, vec![given])),
                    }
                }
            }
            return Ok(());
        };
        if self.kept.bodies().callers[at].ended {
            return Err(Wrong::Recursion);
        }
        let parameters = self.kept.bodies().callers[at].parameters;
        let arguments = self.arguments_of(arguments, parameters)?;
        self.kept.bodies_mut().callers[at].calls.push(arguments);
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
        let parameters = self.kept.bodies().parameters[parameters].clone();
        (0..arguments.count())
            .map(|position| {
                let value = self
                    .machine
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())?;
                let forced = self.machine.force(self.writer, value)?;
                Ok(if self.machine.flexible(forced).is_some() {
                    Argument::Later(value)
                } else {
                    Argument::Read(self.passed(value, &parameters)?)
                })
            })
            .collect()
    }
}

/// Where the walk stands among the bodies in work: a part of what typing
/// keeps, written by the methods of this module alone. The bodies and
/// the entries of labels in work, the bodies and entries begun since the
/// mentions were last taken, the parameters each is read against, what
/// the parameters of labels and join points stand for, and the mention
/// typed last, which the call typed next may be of.
pub(crate) struct Bodies {
    callers: Vec<Caller>,
    /// How many bodies were begun: the serial of the next.
    begun: u64,
    /// Each body begun since the mentions were last taken, by its serial
    /// less `bodies_from`, for a walk taken up to stand in again.
    begun_bodies: Vec<BodyBegun>,
    bodies_from: u64,
    /// Each entry of a label begun since the mentions were last taken,
    /// by its serial: the label, and the entry it was begun inside.
    begun_labels: Vec<(Local, Option<u32>)>,
    /// The binders of each body begun since the mentions were last
    /// taken, which what an argument is is read against.
    parameters: Vec<Vec<Local>>,
    /// The mention typed last (`recursion.rs`), which the call typed next
    /// may be of.
    callee: Option<usize>,
    /// Each label whose entry is walked, innermost last.
    labels: Vec<LabelEntry>,
    /// Each parameter of a label or of a join point, with what each call
    /// of it gave it: what it is of the binders of a body is the least of
    /// those.
    stands_for: Vec<(Local, Vec<Value>)>,
    /// Each join point whose function was walked, with its binders: a
    /// call of it after gives each binder a value it stands for.
    joins_walked: Vec<(Local, Vec<Local>)>,
    /// The member whose body the rules began first in the statement in
    /// work (`body_begins`): the end of the statement reads it, and no
    /// attempt takes it back.
    first_body: Option<Member>,
}

/// What `Bodies::mark` keeps, to come back to.
pub(crate) struct BodiesMark {
    callers: Vec<Caller>,
    parameters: Vec<Vec<Local>>,
    callee: Option<usize>,
    labels: Vec<LabelEntry>,
    stands_for: Vec<(Local, Vec<Value>)>,
    joins_walked: Vec<(Local, Vec<Local>)>,
}

impl Default for Bodies {
    fn default() -> Self {
        Self::new()
    }
}

/// What is in work comes back by a copy.
impl Part for Bodies {
    type Mark = BodiesMark;

    fn mark(&mut self) -> BodiesMark {
        let Self {
            callers,
            // A body or an entry begun is told by its serial, which an
            // attempt given up does not take back.
            begun: _,
            begun_bodies: _,
            bodies_from: _,
            begun_labels: _,
            parameters,
            callee,
            labels,
            stands_for,
            joins_walked,
            // Read where the statement ends, which no attempt cuts.
            first_body: _,
        } = self;
        BodiesMark {
            callers: callers.clone(),
            parameters: parameters.clone(),
            callee: *callee,
            labels: labels.clone(),
            stands_for: stands_for.clone(),
            joins_walked: joins_walked.clone(),
        }
    }

    fn keep(&mut self, _: BodiesMark) {}

    fn back(&mut self, mark: BodiesMark) {
        let BodiesMark {
            callers,
            parameters,
            callee,
            labels,
            stands_for,
            joins_walked,
        } = mark;
        self.callers = callers;
        self.parameters = parameters;
        self.callee = callee;
        self.labels = labels;
        self.stands_for = stands_for;
        self.joins_walked = joins_walked;
    }
}

impl Bodies {
    pub(in crate::kernel) fn new() -> Self {
        Self {
            callers: Vec::new(),
            begun: 0,
            begun_bodies: Vec::new(),
            bodies_from: 0,
            begun_labels: Vec::new(),
            parameters: Vec::new(),
            callee: None,
            labels: Vec::new(),
            stands_for: Vec::new(),
            joins_walked: Vec::new(),
            first_body: None,
        }
    }

    /// The parameters at a place among those of the bodies begun.
    pub(super) fn parameters(&self, at: usize) -> &[Local] {
        &self.parameters[at]
    }

    /// The mentions are taken: no body is in work, and no call is of the
    /// mention typed last.
    pub(super) fn leave_all(&mut self) {
        self.callers.clear();
        self.callee = None;
    }

    /// The mentions were taken: what the bodies begun were read against
    /// goes, and the next body begun is the first of its own count.
    pub(super) fn statement_ends(&mut self) {
        self.parameters.clear();
        self.stands_for.clear();
        self.joins_walked.clear();
        self.begun_bodies.clear();
        self.bodies_from = self.begun;
        self.begun_labels.clear();
    }

    /// The mentions moved, as `moved` says of each: the one typed last
    /// is where it moved, or none where it was taken.
    pub(super) fn callee_moved(&mut self, moved: impl Fn(usize) -> Option<usize>) {
        self.callee = self.callee.and_then(moved);
    }

    /// The member whose body the rules began first in the statement in
    /// work.
    pub(in crate::kernel) fn first_body(&self) -> Option<Member> {
        self.first_body
    }

    /// The member whose body the rules began first, taken: the statement
    /// in work ended.
    pub(in crate::kernel) fn take_first_body(&mut self) -> Option<Member> {
        self.first_body.take()
    }

    /// What the calls of a parameter of a label or of a join point gave
    /// it, where it is one. O(those parameters).
    pub(super) fn stands_for(&self, local: Local) -> Option<&[Value]> {
        self.stands_for
            .iter()
            .rfind(|(parameter, _)| *parameter == local)
            .map(|(_, given)| given.as_slice())
    }

    /// The body in work ends: it is in work no more, and where its
    /// parameters were last stays for a walk taken up that stood in it.
    pub(in crate::kernel) fn body_ends(&mut self) -> Option<Caller> {
        let caller = self.callers.pop()?;
        if let Some(begun) = caller
            .serial
            .checked_sub(self.bodies_from)
            .and_then(|at| self.begun_bodies.get_mut(at as usize))
        {
            begun.parameters = caller.parameters;
        }
        Some(caller)
    }

    pub(in crate::kernel) fn body_begins(&mut self, body: Body) -> AwaitedBody {
        // The member whose body the rules begin first in a statement is
        // the one its logs are kept under (`ends.rs`).
        if let (true, Body::Member(member)) = (self.callers.is_empty(), body) {
            self.first_body.get_or_insert(member);
        }
        self.parameters.push(Vec::new());
        let serial = self.begun;
        self.begun += 1;
        let parameters = self.parameters.len() - 1;
        self.begun_bodies.push(BodyBegun {
            body,
            parameters,
            around: self.callers.last().map(|caller| caller.serial),
        });
        self.callers.push(Caller {
            body,
            parameters,
            serial,
            calls: Vec::new(),
            ended: false,
        });
        AwaitedBody { serial }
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
    pub(in crate::kernel) fn stand_where(&mut self, stood: Stood) -> Result<SetAside, Wrong> {
        let mut bodies = Vec::new();
        let mut at = stood.body;
        while let Some(serial) = at {
            let begun = serial
                .checked_sub(self.bodies_from)
                .and_then(|index| self.begun_bodies.get(index as usize))
                .ok_or(Wrong::malformed())?;
            bodies.push((serial, *begun));
            at = begun.around;
        }
        bodies.reverse();
        let mut entries = Vec::new();
        let mut at = stood.label;
        while let Some(serial) = at {
            let (label, around) = *self
                .begun_labels
                .get(serial as usize)
                .ok_or(Wrong::malformed())?;
            entries.push((serial, label));
            at = around;
        }
        entries.reverse();
        let live = self
            .callers
            .iter()
            .zip(&bodies)
            .take_while(|(caller, (serial, _))| caller.serial == *serial)
            .count();
        let above = self.callers.split_off(live);
        for &(serial, begun) in &bodies[live..] {
            self.callers.push(Caller {
                body: begun.body,
                parameters: begun.parameters,
                serial,
                calls: Vec::new(),
                ended: true,
            });
        }
        let labels = self
            .labels
            .iter()
            .zip(&entries)
            .take_while(|(entry, (serial, _))| entry.serial == *serial)
            .count();
        let labels_above = self.labels.split_off(labels);
        for &(serial, label) in &entries[labels..] {
            self.labels.push(LabelEntry {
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
            callee: self.callee.take(),
        })
    }

    /// Gives back what `stand_where` set aside, once the walk taken up is
    /// done: what ended stands no more.
    pub(in crate::kernel) fn stand_back(&mut self, aside: SetAside) {
        let SetAside {
            bodies,
            above,
            labels,
            labels_above,
            callee,
        } = aside;
        self.callers.truncate(bodies);
        self.callers.extend(above);
        self.labels.truncate(labels);
        self.labels.extend(labels_above);
        self.callee = callee;
    }

    /// Says that what is walked until `join_body_calls` ends it is the
    /// function of the join point `local`, which is given the answer.
    pub(crate) fn join_body_begins(&mut self, local: Local) -> AwaitedBody {
        self.body_begins(Body::Join(local))
    }

    /// The function whose rule starts is the body `awaited`, which must
    /// be the body in work. The answer says what that body is: of a
    /// definition, or of a join point, whose function is counted as one
    /// (`log.rs`).
    pub(crate) fn function_of_caller(&mut self, awaited: AwaitedBody) -> Result<bool, Wrong> {
        let caller = match self.callers.last_mut() {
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
        match self.callers.last() {
            Some(caller) if caller.serial == awaited.serial => {}
            _ => return Err(Wrong::malformed()),
        }
        self.fresh_parameters();
        Ok(())
    }

    /// Gives the body in work a new list of parameters, which the binders
    /// of the function or the function type whose rule starts fill.
    fn fresh_parameters(&mut self) {
        let parameters = &mut self.parameters;
        if let Some(caller) = self.callers.last_mut()
            && !parameters[caller.parameters].is_empty()
        {
            parameters.push(Vec::new());
            caller.parameters = parameters.len() - 1;
        }
    }

    /// A binder of the function that is the body in work.
    pub(crate) fn parameter_of_caller(&mut self, local: Local) {
        if let Some(caller) = self.callers.last() {
            self.parameters[caller.parameters].push(local);
        }
    }

    /// The innermost body in work of a definition.
    pub(crate) fn member_in_work(&self) -> Option<(Member, usize)> {
        self.callers
            .iter()
            .rev()
            .find_map(|caller| match caller.body {
                Body::Member(member) => Some((member, caller.parameters)),
                Body::Join(_) => None,
            })
    }

    /// Says that the entry of a label is walked until `label_entered`:
    /// what a call of it gives each parameter is kept.
    /// Whether a callee is a label whose entry is walked: a call of it is
    /// a jump to the rest of its sequence, and no call of a function.
    /// O(the labels in work).
    pub(crate) fn jumps_to(&self, callee: Callee) -> bool {
        match callee {
            Callee::Known(callee) => {
                matches!(callee.local(), Some(local) if self.labels.iter().any(|entry| entry.label == local))
            }
            // A label is a local, never an unknown.
            Callee::ErasedUnknown => false,
        }
    }

    pub(crate) fn label_entry_begins(&mut self, label: Local) {
        let serial = self.begun_labels.len() as u32;
        let around = self.labels.last().map(|entry| entry.serial);
        self.begun_labels.push((label, around));
        self.labels.push(LabelEntry {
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
        let Some(LabelEntry { calls, .. }) = self.labels.pop() else {
            return;
        };
        for (position, &local) in parameters.iter().enumerate() {
            let given = calls
                .iter()
                .filter_map(|arguments| arguments.get(position).copied())
                .collect();
            self.stands_for.push((local, given));
        }
    }
}
