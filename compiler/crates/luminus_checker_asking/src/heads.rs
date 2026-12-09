//! The head of a loop, where its entry and its calls meet
//! (`language/values.md`, `loop`, The carried type;
//! `language/syntax.md`, Where paths meet), and the readers where a
//! step stands. The decision over the paths is `luminus_checker`, `loop_heads.rs`.
//!
//! **The parts.** A value used once that a loop carries, whose type is a
//! former called on arguments, is typed at the head of a turn as that
//! former called on one unknown for each argument, made in the join
//! point's telescope where its binder stands (`luminus_checker`, `signature.rs`, `signature`):
//! a function of the binders before it, the written variables, the opened
//! binder and the values carried before it, as a telescope types each
//! binder over those before it. So a part kept at its value at the entry
//! may name a token carried before it, as a shell's `taken` names a field
//! of the record it was cut from. The join point has one more binder, erased, after its written
//! variables: the opened parts, whose type is an unknown solved, once the
//! body is walked, to the tuple of their types, as a lambda's environment
//! is (`luminus_checker`, `environment.rs`).
//!
//! **Logs** (`language/syntax.md`, Where paths meet, Logs). An argument
//! that is a log of the token's former is `join(t0, E)` at the head, `t0`
//! the index at the entry and the part `E` what the turns added, since a
//! log only grows (`luminus_checker`, `signature.rs`, `Parted::argument_of`): so a step that reads
//! the index reads the entry's under the part, and no step keeps the part
//! for reading `t0`. The value of `E` at the entry is the unit, and at
//! each call what the turn did, `did`, the index at the head of the turn
//! taken off the call's as it stands, after `E`: `join(E, did)`, with one
//! more cast along the law of associativity where the two groupings do not
//! convert (`log_entries::taken_off`, `grown`). The token the entry and
//! each call give is cast along the laws that took it (`Answered`,
//! `entry_casts`), and what the turn did is kept with them (`Turned`),
//! which a turn of a server loop reads.
//! A call whose index does not hold `t0` so is LUS2001 there. `E` is then
//! decided as any part. No step keeps it (`keeps`): one that takes the
//! index apart reads it with `E` open; a request that compares it waits
//! on `E`. At an end of a path the request waits for the decision, since
//! the entry, the calls and the exits are one meeting
//! (`luminus_checker_tokens`, `stages.rs`, `Boundary::heads_since`), and a
//! call that opened `E` is named beside what it refuses (`opened_at`).
//! Elsewhere the rest of its block reads what it took, so the end of its
//! statement keeps `E` (`kept_where_requests_wait`), as a press where
//! other paths meet does (`kept_where_pressed`).
//!
//! **One walk.** The body is walked once with the parts as unknowns. A
//! step that compares a part with a value fixes it to that value, as any
//! unknown is fixed; a step that must read a part it cannot fix waits on
//! it. A call of the loop is a path: it reads which token answers each
//! part's token there, and each value carried before it that a part's
//! value at the entry names, as an end of a `match` does (`luminus_checker`, `meetings.rs`): the
//! binder itself where no use on the path spent it, else the live token
//! of its former that keeps the most of its type. Its arguments are the
//! path's values of the parts. The call then waits on the type of the
//! opened parts (`luminus_checker`, `steps.rs`, `Step::Turn`).
//!
//! **The decision.** Once the body is walked, each part no step fixed is
//! decided over the paths: kept, the value at the entry; else following a
//! written variable whose value at the entry it is, or the number of one
//! through the view of its type, in the order of their bindings; else
//! opened. Each part starts at its first candidate. A round compares, at
//! every call, each part not opened with what its candidate is there, the
//! value at the entry or the variable read over the current values, and
//! each value carried before the part that the value at the entry names
//! read as the token the call gives for it (`named_before`), by
//! conversion and then decided equality (`meetings::same_part`), with
//! every part solved to its candidate in an attempt given up after. Every
//! part that fails at some call moves to its next candidate, all at once,
//! so no order of the parts or of the calls is read. A comparison that
//! waits fails: a part a step waits on whose value waits on that step is
//! opened. This is Houdini (Flanagan and Leino, "Houdini, an annotation
//! assistant for ESC/Java", FME 2001), the fixpoint of Liquid Types over
//! their unknown refinements (Rondon, Kawaguchi and Jhala, PLDI 2008),
//! here over the candidates the meeting's rule gives a part. The parts
//! are then solved, the opened ones to the fields of the opened binder,
//! and each call taken up is the call of the join point, which the
//! rules check against its telescope as it checks any call.
//!
//! **A step that cannot wait.** A step that takes a value apart where it
//! stands, as a read of a cell takes apart the equation of what it read,
//! has the rest of its block read under what it takes apart, so it cannot
//! wait for the decision (`language/values.md`, `loop`, The carried type).
//! A part it reads is kept there, the strongest candidate, and the
//! decision leaves it so: a call that gives it another value does not fit
//! its join point, LUS2001 at the call. Such a step reads through one door,
//! whatever it reads. A comparison as it stands is the door itself: the
//! rules answer it equal, apart, or with the unknowns it waits on
//! (`AsItStands`), and the checker's one reader of that answer,
//! `Asking::converts_where_it_stands`, keeps each part those unknowns
//! reach and compares again (`compared_where_it_stands`). So no step
//! takes "not decided yet" for "apart": the two-valued comparison is the
//! rules' own (`pub(crate)`), and the one that counts a part as
//! differing, `converts_with_parts_open`, is asked only where a part that
//! differs opens or a goal is read (a mark `tidy(decides
//! converts_with_parts_open)` on each). The search cannot wait instead: its moves stand in front
//! of its statement and the rest of the body is read under them, while a
//! part is decided once the whole body is walked. Only the comparison is
//! asked again, and it keeps nothing where it answers no. A reading
//! whose answer, where it finds one, holds whatever a part becomes, as
//! two types found one or entries found by such comparisons, is read
//! first with every part open and keeps none, and through the door only
//! where it finds nothing so (`found_where_it_stands`): a probe on the
//! way to an answer keeps nothing. Any other
//! reading reads through `where_it_stands`: the rules note each unknown
//! a reading meets unsolved where a rule needs its value (`Readings::met`),
//! so the door keeps what the answer rested on before it is used, and the
//! parts that an unknown it rested on waits for through a comparison. A
//! reading of a rule that takes a value apart is the one reader
//! of its question (`luminus_tidy`, `decides`); a reading that refuses for an unknown
//! rested on it (`refusing_where_it_stands`), and a rule
//! whose premises are parts, which reads a part before it takes it,
//! rests where that reading meets an unknown, and its one driver keeps
//! what it met here (`kept_where_read`, `parts.rs`). The search keeps a
//! token whose address starts from a part under no root
//! (`addresses::Root::PartOfAHead`), so the address is read only where a
//! search at an address compares with it. The rewrite `through-loop` of the
//! test of meetings carries every token of every program with parts. A part is solved by no solution that makes an
//! unknown beside it, which nothing would decide (`Restricts::Nothing`):
//! that pair waits, and the door keeps the part.
//!
//! Time: for each round, O(the calls times the parts) comparisons, each
//! a conversion or a decided goal; at most the parts times (the written
//! variables + 2) rounds. Space: for each call, a value for each part. A
//! comparison where a step stands: one, and one more for each part it
//! keeps.

use crate::view::AskingKept;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::waited::{Juncture, Unwritten, Waited};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{AsItStands, Step, Typed, Value};

use crate::view::Asking;
use luminus_checker_state::checker::{
    Parts, Reading as _, Refused, Stop, Stopping, node as at_node,
};

mod most;
pub(crate) use most::keeping_most;
pub use most::{Most, argument_types, arguments, as_written, covering, differing, most};

/// The head of a loop in work or decided, by its place among
/// `Asking::heads`.
pub struct Head<'s> {
    pub node: Node,
    /// The join point, and what its calls give before the opened parts
    /// and after them.
    pub join: luminus_rules::Local,
    pub written: Vec<&'s str>,
    pub carried: Vec<Handed<'s>>,
    /// The binder of the parts, as the signature holds it, and what the
    /// calls wait on, an unknown type the decision solves.
    opened: Option<(luminus_rules::Local, Unknown)>,
    pub parts: Vec<Part<'s>>,
    pub paths: Vec<Path>,
    /// For each part, where the decision left it; none before it.
    pub decided: Option<Vec<Choice>>,
    body: Option<Body>,
}

/// The heads of the loops of the definition in work, in work or
/// decided, each changed in place as its calls are walked: an attempt
/// given up takes back what it changed of one and the ones it opened
/// (`luminus_checker_state`, `checker.rs`, `Attempt`).
pub(crate) type Heads<'s> = luminus_structures::TrailedRows<Head<'s>, Change>;

/// What undoes a change to a head in place: what the change overwrote.
pub enum Change {
    /// A call walked: its path is taken off.
    PathPushed,
    PathAt {
        path: usize,
        before: Option<Unknown>,
    },
    Decided(Option<Vec<Choice>>),
    Body(Option<Body>),
}

impl luminus_structures::Undo<Head<'_>> for Change {
    fn undo(self, head: &mut Head<'_>) {
        match self {
            Self::PathPushed => {
                head.paths.pop();
            }
            Self::PathAt { path, before } => head.paths[path].at = before,
            Self::Decided(before) => head.decided = before,
            Self::Body(before) => head.body = before,
        }
    }
}

/// The written variables a part's value at the entry is, as `Part`
/// holds them.
pub type Follows<'s> = Vec<(&'s str, Value, Option<crate::views::ViewOf>)>;

/// A part of the type of a value the loop carries.
pub struct Part<'s> {
    /// Which value carried, by its place, and which argument of its type.
    pub carried: usize,
    pub argument: u32,
    pub unknown: Unknown,
    /// Its type, as the telescope reads it where the binder stands.
    pub type_: Value,
    /// Its value at the entry, in the scope around the loop.
    pub entry: Value,
    /// The written variables whose value at the entry it is, in the order
    /// of their bindings: the name, the local around the loop, and the view
    /// of its type where its number is the part.
    pub follows: Follows<'s>,
    /// Where the argument is a log of the token's former, the log and its
    /// index at the entry, `t0`: the argument is `join(t0, part)`, the part
    /// what the turns added, the unit at the entry, and at each call its
    /// index taken `t0` off.
    pub log: Option<LogStart>,
}

/// A log of a value carried and its index at the entry, `t0`.
pub type LogStart = (crate::log_entries::Log, Value);

/// The body of the loop as the decision reads it: how the scope around
/// reads over its binders (the binders a call gives, the first at
/// `level`), those binders, of which a part is a function of the ones
/// before its value, and the opened binder among them.
pub struct Body {
    rebinding: Rebinding,
    level: WriterLevel,
    given: usize,
    spine: Vec<luminus_rules::Local>,
    opened: Option<luminus_rules::Local>,
}

/// A call of the loop: where it stood, by the unknown that stands for
/// it, and the value of each part there, none where no token answers.
pub struct Path {
    pub at: Option<Unknown>,
    /// The token that answers each value carried with parts, by its place,
    /// with the casts that show its index at each log is `join(t0, part)`.
    pub answers: Vec<Answered>,
    pub values: Vec<Option<Value>>,
    /// The type of each part's place at the call, read over the token's
    /// own arguments before it.
    pub types: Vec<Option<Value>>,
}

/// The token that answers a value carried with parts on a path: the
/// value's place, the token, and the casts along a log's laws that make
/// its type the binder's (`log_entries::taken_off`), none where every step
/// converts; and, at a log, what the turn did (`Turned`).
#[derive(Clone)]
pub struct Answered {
    pub carried: usize,
    pub held: crate::token_requests::Held,
    pub casts: Vec<Along>,
    pub turned: Option<Turned>,
}

/// What a turn did to a log of the token that answers on a path: `done`,
/// the index at the head of the turn, `join(t0, E)`, taken off the index
/// at the call, gives `did`, and the first `casts` of the path's casts
/// make the token's index `join(done, did)`; the rest regroup it to the
/// binder's, `join(t0, join(E, did))` (`grown`). So a turn of a server
/// loop reads the one taking off the head read, its `did` and its casts
/// (`luminus_checker`, `servers.rs`).
#[derive(Clone, Copy)]
pub struct Turned {
    pub done: Value,
    pub did: Value,
    pub casts: usize,
}

/// What a part is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Choice {
    /// A step fixed it.
    Fixed,
    Kept,
    /// It follows the written variable of its `follows` at this place.
    Follows(usize),
    /// It is the field of this place of the opened binder.
    Opened(u32),
}

impl<'s> Head<'s> {
    pub fn new(
        node: Node,
        (join, written, carried): (luminus_rules::Local, Vec<&'s str>, Vec<Handed<'s>>),
        opened: Option<(luminus_rules::Local, Unknown)>,
        parts: Vec<Part<'s>>,
    ) -> Self {
        Self {
            node,
            join,
            written,
            carried,
            opened,
            parts,
            paths: Vec::new(),
            decided: None,
            body: None,
        }
    }
}

/// The body of the loop begins: how it reads the scope around, and the
/// binders a call gives, the written variables, the opened binder and
/// what is carried, of which each part is a function of those before
/// its value.
pub fn enters(
    asking: &mut crate::view::AskingKept<'_>,
    head: usize,
    (rebinding, level, given): (Rebinding, WriterLevel, usize),
    binders: &[luminus_rules::Local],
) {
    let spine = binders.to_vec();
    let opened = spine.get(asking.heads[head].written.len()).copied();
    let body = Body {
        rebinding,
        level,
        given,
        spine,
        opened,
    };
    asking
        .heads
        .change(head, |at| ((), Change::Body(at.body.replace(body))));
}

/// Whether a head has parts the decision has not decided yet: a call of
/// its loop then waits.
pub fn waits(asking: &AskingKept<'_>, head: usize) -> bool {
    let at = &asking.heads[head];
    at.opened.is_some() && at.decided.is_none()
}

/// The unknown a call of the loop waits on: the type of the opened parts.
pub fn waited_on(asking: &AskingKept<'_>, head: usize) -> Option<Unknown> {
    asking.heads[head].opened.map(|(_, unknown)| unknown)
}

/// What a path's index at a log added to the index at the entry, as it
/// stands (`log_entries::taken_off`): the head decides the part by it.
/// Where the index at the head of the turn, `done`, is given, it is
/// taken off first: what the turn did, `did`, and the part `E` that
/// `done` is `join(t0, E)` of give the entries `join(E, did)`, with a
/// cast along the law of associativity where the two groupings do not
/// convert (`Turned`). Else, as at the entry, `t0` is taken off the
/// index. Time: one or two takings off, and one comparison.
// tidy(decides converts_with_parts_open): whether what the turns before and the turn added are one
// grouping, where a head decides its parts by it
pub fn grown(
    check: &mut Asking<'_, '_>,
    (log, start): (&crate::log_entries::Log, Value),
    done: Option<Value>,
    index: Value,
    argument: u32,
) -> Stopping<Option<(crate::log_entries::Taken, Option<Turned>)>> {
    let path = [
        luminus_rules::Step::Unfold,
        luminus_rules::Step::Argument(argument),
    ];
    let stands = crate::shapes::Stands::AsItStands;
    if let Some(done) = done
        && let Some(before) =
            crate::log_entries::taken_off(check, stands, log, start, (done, &path))?
        && before.steps.is_empty()
        && let Some(turn) = crate::log_entries::taken_off(check, stands, log, done, (index, &path))?
    {
        let mut steps = turn.steps;
        let casts = steps.len();
        let entry = crate::log_entries::joined(check, log, before.entry, turn.entry)?;
        let after = crate::log_entries::joined(check, log, done, turn.entry)?;
        let to = crate::log_entries::joined(check, log, start, entry)?;
        if !check.converts_with_parts_open(after, to)? {
            let proof =
                crate::log_entries::associated(check, log, [start, before.entry, turn.entry])?;
            steps.push(Along {
                path: path.to_vec(),
                of: log.of,
                to,
                proof,
            });
        }
        let turned = Turned {
            done,
            did: turn.entry,
            casts,
        };
        return Ok(Some((
            crate::log_entries::Taken { entry, steps },
            Some(turned),
        )));
    }
    Ok(
        crate::log_entries::taken_off(check, stands, log, start, (index, &path))?
            .map(|taken| (taken, None)),
    )
}

/// The token that answered each value carried with parts on a path, by
/// the value's place: the call gives it, cast along a log's laws, and
/// where its type is proved the binder's (`checked::checked`).
pub fn answers(asking: &AskingKept<'_>, head: usize, path: usize) -> Vec<Answered> {
    asking.heads[head].paths[path].answers.clone()
}

/// What the entry gives each value carried with a log, as a call does: the
/// casts that show the index there, `t0`, is `join(t0, unit)`, where that
/// does not convert (`log_entries::taken_off`).
pub fn entry_casts(
    check: &mut Asking<'_, '_>,
    head: usize,
) -> Stopping<Vec<(usize, Vec<crate::heads::Along>)>> {
    let parts: Vec<(usize, u32, Option<LogStart>)> = check.asking.heads[head]
        .parts
        .iter()
        .map(|part| (part.carried, part.argument, part.log))
        .collect();
    let mut casts = Vec::new();
    for (carried, argument, log) in parts {
        let Some((log, start)) = log else {
            continue;
        };
        if let Some((taken, _)) = grown(check, (&log, start), None, start, argument)?
            && !taken.steps.is_empty()
        {
            casts.push((carried, taken.steps));
        }
    }
    Ok(casts)
}

/// Where a path's call stands: the unknown that stands for it, which
/// waits on the head.
pub fn stands(check: &mut AskingKept<'_>, head: usize, path: usize, at: Unknown) {
    check.heads.change(head, |head| {
        let before = head.paths[path].at.replace(at);
        ((), Change::PathAt { path, before })
    });
}

/// The values carried before a part's own whose local outside its value
/// at the entry names, by their place, with that local: a call gives a
/// token for each, and the part kept is its value at the entry read over
/// those tokens (`language/values.md`, `loop`, The carried type).
/// O(the locals the value names, and the values carried before it).
pub fn named_before(
    check: &mut Asking<'_, '_>,
    head: usize,
    part: usize,
) -> Stopping<Vec<(usize, luminus_rules::Local)>> {
    let entry = check.asking.heads[head].parts[part].entry;
    let named =
        luminus_rules::HoldsCounting::counting(&mut check.checker.rules).locals_named(entry)?;
    let at = &check.asking.heads[head];
    let Some(body) = at.body.as_ref() else {
        return Ok(Vec::new());
    };
    let first = at.written.len() + usize::from(body.opened.is_some());
    Ok((0..at.parts[part].carried)
        .filter_map(|index| {
            let local = body.rebinding.stood_for(first + index)?;
            named.contains(&local).then_some((index, local))
        })
        .collect())
}

/// The token that answers a value carried at a call, as at an end of a
/// `match`: the binder where no use on the path spent it, else the live
/// token of its former, not taken already, that keeps the most of the
/// binder's type. None where none does, or two keep as much: the call
/// says it when it is taken up.
pub fn answering(
    check: &mut Asking<'_, '_>,
    handed: Handed<'_>,
    taken: &[crate::token_requests::Held],
) -> Stopping<Option<crate::token_requests::Held>> {
    let local = crate::heads::standing(check.checker, handed)?;
    let type_ = check.checker.rules.local_type(local);
    if luminus_checker_state::path_index::spent(check.checker, local, &[])?.is_none() {
        return Ok(Some(crate::token_requests::Held {
            local,
            path: Vec::new(),
            type_,
        }));
    }
    crate::heads::keeping_most(check, type_, taken)
}

/// A reading by a step that cannot wait, the one door through which such
/// a step reads (`language/values.md`, The carried type): `read` runs,
/// and each part of a head that waits that it met unsolved, by the
/// rules' one record of what a reading met (`Check::rested_on`), is
/// kept, its value at the entry, and `read` runs again, until it meets
/// none that can be kept. So whatever `read` reads, a part it rested on
/// is kept before its answer is used. `read` writes nothing: it may run
/// again. A part kept so where it cannot be written in the body is left
/// for the step to say.
/// Time: the cost of `read` once, and again for each round that keeps
/// a part, at most the parts of the heads that wait.
pub fn where_it_stands<'s, L: crate::view::HoldsAsking<'s>, T>(
    check: &mut L,
    mut read: impl FnMut(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    loop {
        let start = check.checker().rules.converting().reading_starts();
        let answer = read(check);
        if !any_waits(check.asking().asking) {
            return answer;
        }
        let mut rested = check.checker().rules.converting().rested_on(start);
        // A reading that waits on an unknown rested on it.
        if let Err(stop) = &answer {
            use luminus_checker_state::waited::{AnswerOrWait, Waited};
            match stop.keeping() {
                Ok(AnswerOrWait::Waits(on)) if !rested.contains(&on) => rested.push(on),
                Ok(AnswerOrWait::Waits(_)) | Err(_) => {}
            }
        }
        if !kept_rested(&mut check.asking(), &rested)? {
            return answer;
        }
    }
}

/// A reading whose answer, where it finds one, holds whatever a part of
/// a loop's head becomes, as two values found one by conversion or the
/// entries of a log found by such comparisons: it is read first with
/// every part open, as it stands, and keeps none; only where it finds
/// nothing so is it read through the door (`where_it_stands`), which
/// keeps the parts it rests on. So the door keeps a part only for an
/// answer that rests on it, never for a probe on the way to one.
/// Time: the reading once, and as `where_it_stands` where it finds
/// nothing as it stands.
pub fn found_where_it_stands<'s, L: crate::view::HoldsAsking<'s>, T>(
    check: &mut L,
    mut read: impl FnMut(&mut L, crate::shapes::Stands) -> Stopping<Option<T>>,
) -> Stopping<Option<T>> {
    if let Some(found) = read(check, crate::shapes::Stands::AsItStands)? {
        return Ok(Some(found));
    }
    where_it_stands(check, |check| {
        read(check, crate::shapes::Stands::WhereTheStepStands)
    })
}

/// `where_it_stands` of a reading of the rules that answers its refusal:
/// a refusal for an unknown is what the reading rested on, as through the
/// door, and where it reaches no part to keep it the reading waits on it,
/// passed up; any other refusal is the answer. Time: as `where_it_stands`.
pub fn refusing_where_it_stands<'s, L: crate::view::HoldsAsking<'s>, T>(
    check: &mut L,
    mut read: impl FnMut(&mut L) -> Result<T, luminus_rules::Refusal>,
) -> Stopping<Result<T, Refused>> {
    where_it_stands(check, |check| read(check).decided())
}

/// A rule that cannot wait read a part where its step
/// stands and met the unknowns `met` (`luminus_rules`, `PartStep::Rests`):
/// each part of a head that waits that they reach is kept, as through
/// `where_it_stands`, and the answer is whether any was, so the rule
/// reads again. O(what `rested_parts` costs), once a round.
pub(crate) fn kept_where_read(check: &mut Asking<'_, '_>, met: &[Unknown]) -> Stopping<bool> {
    if !any_waits(check.asking) {
        return Ok(false);
    }
    kept_rested(check, met)
}

/// Whether a part of a token is the whole (`Check::is_whole`), read where
/// the step stands: a part of a loop's head the comparison waits on is
/// kept, and compared again. Where it waits on an unknown no part
/// reaches, it waits on it. The one reader of it in the checker.
// tidy(decides is_whole): the one reader of whether a part is the whole where a step stands
pub fn is_whole(check: &mut Asking<'_, '_>, token: Value, part: Value) -> Stopping<bool> {
    where_it_stands(check, |check| Ok(check.typing().is_whole(token, part)?))
}

/// Whether two values convert as they stand, read where the step stands
/// (`language/values.md`, The carried type): equal, or apart whatever is
/// solved later, and where the comparison waits on an unknown, each part
/// of a head that waits that the unknown reaches is kept and the two are
/// compared again; where it reaches none, they are not known to be one.
/// So "not decided yet" is never read as "apart" where a part would
/// decide it: what a step chooses by the answer holds once the head is
/// decided. A comparison writes nothing it keeps where it answers no
/// (`Check::compared_as_it_stands`), so it is the only thing done again.
/// Time: one comparison, and one more for each round that keeps a part,
/// at most the parts of the heads that wait.
fn compared_where_it_stands<'s, L: crate::view::HoldsAsking<'s>>(
    check: &mut L,
    compare: impl Fn(&mut L) -> Result<AsItStands, luminus_rules::Wrong>,
) -> Stopping<bool> {
    loop {
        match compare(check)? {
            AsItStands::Equal => return Ok(true),
            AsItStands::Apart => return Ok(false),
            AsItStands::Waits(on) => {
                if !any_waits(check.asking().asking) || !kept_rested(&mut check.asking(), &on)? {
                    return Ok(false);
                }
            }
        }
    }
}

impl Asking<'_, '_> {
    /// Whether two values convert as they stand, where the step stands:
    /// the one comparison as they stand of the checker, which keeps a
    /// part of a loop's head the answer would rest on
    /// (`compared_where_it_stands`).
    // tidy(decides compared_as_it_stands_asked): the door: a comparison where a step stands
    pub fn converts_where_it_stands(&mut self, left: Value, right: Value) -> Stopping<bool> {
        compared_where_it_stands(self, |check| {
            check
                .checker
                .rules
                .converting()
                .compared_as_it_stands_asked(left, right)
        })
    }

    /// `converts_where_it_stands` with their levels aside: whether they are
    /// one shape, as the sides of an equation are read.
    // tidy(decides compared_levels_aside): the door, with levels aside
    pub fn converts_levels_aside_where_it_stands(
        &mut self,
        left: Value,
        right: Value,
    ) -> Stopping<bool> {
        compared_where_it_stands(self, |check| {
            check
                .checker
                .rules
                .converting()
                .compared_levels_aside(left, right)
        })
    }

    /// Whether two values convert as they stand, where a part of a loop's
    /// head not decided yet counts as differing: the question of a
    /// meeting and of a head's decision, where a part that differs opens,
    /// and of the reading of a goal, where a leaf apart proves less. No
    /// part is kept, and no is the answer that holds whatever the part
    /// becomes. Only those ask it.
    // tidy(decides compared_as_it_stands_asked): the comparison where a part that differs opens
    pub fn converts_with_parts_open(&mut self, left: Value, right: Value) -> Stopping<bool> {
        Ok(self
            .checker
            .rules
            .converting()
            .compared_as_it_stands_asked(left, right)?
            == AsItStands::Equal)
    }
}

/// Whether a head of a loop around waits: its parts are unknowns not
/// decided yet, which a reading meets where it stands.
fn any_waits(asking: &AskingKept<'_>) -> bool {
    asking
        .heads
        .iter()
        .any(|head| head.opened.is_some() && head.decided.is_none())
}

/// Keeps each part of a head that waits that the unknowns `met` reach
/// (`rested_parts`), and takes up the comparisons and kinds that wait on
/// the unknowns on the way, held or not, so the reading that goes on
/// reads what they solved; a stage or a walk woken is left to its crate.
/// Whether any part was kept.
fn kept_rested(check: &mut Asking<'_, '_>, met: &[Unknown]) -> Stopping<bool> {
    let (parts, through) = rested_parts(check, met)?;
    let mark = luminus_checker_state::unknowns::woken_so_far(check.checker);
    let mut kept = false;
    for part in parts {
        kept |= keeps(check, part)?;
    }
    if !kept {
        return Ok(false);
    }
    for unknown in through {
        luminus_checker_state::checker::unknowns(check.checker).wake(unknown);
    }
    crate::woken::part_ends(check, mark)?;
    Ok(true)
}

/// The parts of the heads that wait that an answer resting on the
/// unknowns `met` rests on, and the unknowns on the way that steps wait
/// on: what `met` reaches through the comparisons that wait, each of
/// which joins the unknowns it holds with the one it waits on. So a step
/// that reads the `x` a call left out, where the call gave a token
/// carried with its content a part `c` and `.Initialized(x)` against `c`
/// waits, reads `c`: only `c`, once it has a value, fixes `x`.
/// O(the unknowns made since the first head that waits, and the
/// comparisons that wait on them, times their size).
fn rested_parts(
    check: &mut Asking<'_, '_>,
    met: &[Unknown],
) -> Stopping<(Vec<Unknown>, Vec<Unknown>)> {
    let parts: Vec<Unknown> = check
        .asking
        .heads
        .iter()
        .filter(|head| head.opened.is_some() && head.decided.is_none())
        .flat_map(|head| head.parts.iter().map(|part| part.unknown))
        .collect();
    let Some(from) = parts.iter().map(|part| part.index()).min() else {
        return Ok((Vec::new(), Vec::new()));
    };
    if met.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    // Each comparison as the unknowns it joins.
    let mut joins: Vec<Vec<Unknown>> = Vec::new();
    for (on, comparison) in
        luminus_checker_state::checker::unknowns(check.checker).comparisons_waiting(from)
    {
        let mut held = check
            .checker
            .rules
            .converting()
            .unknowns_left(comparison.found())?;
        held.extend(
            check
                .checker
                .rules
                .converting()
                .unknowns_left(comparison.expected())?,
        );
        held.push(on);
        joins.push(held);
    }
    let mut reached: Vec<Unknown> = met.to_vec();
    let mut grew = true;
    while grew {
        grew = false;
        for join in &mut joins {
            if !join.is_empty() && join.iter().any(|unknown| reached.contains(unknown)) {
                for unknown in std::mem::take(join) {
                    if !reached.contains(&unknown) {
                        reached.push(unknown);
                    }
                }
                grew = true;
            }
        }
    }
    let rested = parts
        .into_iter()
        .filter(|part| reached.contains(part))
        .collect();
    Ok((rested, reached))
}

/// Where a call of a loop opened a part at a log that `type_` names, for
/// the note of an error said where more is asked of it (`language/values.md`,
/// `loop`, What is written: "with a note at the call that opened it"): of
/// the first head whose opened binder `type_` names, the first call whose
/// turn added to a log of a part, read off what the call's turn did
/// (`Turned`). A part at a log that a call adds to is opened, since kept
/// that call would not fit; it is read so as the decision applies its
/// choices, where what waited on the part is taken up. None where
/// `type_` names no opened binder. O(the heads, the calls and the
/// parts), on the way to an error.
// tidy(decides converts_with_parts_open): what a turn added, read for the note of an error, where
// no part waits and nothing is kept
pub fn opened_at(
    check: &mut Asking<'_, '_>,
    type_: Value,
) -> Stopping<Option<luminus_names::names::Place>> {
    for head in 0..check.asking.heads.len() {
        let Some(binder) = check.asking.heads[head]
            .body
            .as_ref()
            .and_then(|body| body.opened)
        else {
            continue;
        };
        if !check
            .checker
            .rules
            .converting()
            .names_local(type_, binder)?
        {
            continue;
        }
        for path in 0..check.asking.heads[head].paths.len() {
            for part in 0..check.asking.heads[head].parts.len() {
                let at = &check.asking.heads[head];
                let (Some((log, _)), Some(call)) = (&at.parts[part].log, at.paths[path].at) else {
                    continue;
                };
                let carried = at.parts[part].carried;
                let unit = log.unit();
                let Some(did) = at.paths[path]
                    .answers
                    .iter()
                    .find(|answered| answered.carried == carried)
                    .and_then(|answered| answered.turned.as_ref())
                    .map(|turned| turned.did)
                else {
                    continue;
                };
                if !check.converts_with_parts_open(did, unit)? {
                    let place = luminus_checker_state::checker::unknowns(check.checker)
                        .entry(call)
                        .place;
                    return Ok(Some(place));
                }
            }
        }
    }
    Ok(None)
}

/// Whether `unknown` is a part of a head that waits among the heads from
/// the `since`-th on, those of the loops that began since: where paths
/// that began before them meet, as at an exit, such a part is decided
/// before the paths are, and a step that waits on it waits for that.
pub fn part_of_a_head_since(asking: &AskingKept<'_>, unknown: Unknown, since: usize) -> bool {
    asking.heads.iter().skip(since).any(|head| {
        head.opened.is_some()
            && head.decided.is_none()
            && head.parts.iter().any(|part| part.unknown == unknown)
    })
}

/// Whether `unknown` is a part of a head that waits.
pub(crate) fn waiting_part(asking: &AskingKept<'_>, unknown: Unknown) -> bool {
    part_of_a_head_since(asking, unknown, 0)
}

/// A step that cannot wait met `unknown` (`where_it_stands`): where it is
/// a part of a head that waits, inside its body, it is kept, and the
/// answer is whether it was. A part is a function of the body's binders,
/// so before the body begins, as where the entry's call is read, there is
/// nothing to keep it over, and it waits for the decision. What the
/// keeping itself meets, as it writes the value at the entry over the
/// body's binders, whose types name other parts, is no reading of the
/// step: it is taken back from what the step met, so a step keeps only
/// a part it read (`language/values.md`, `loop`: "A part such a step
/// reads is kept"), and never an index at a log for a type that names it.
/// A part at a log is kept by no such step: a step that reads the index
/// reads `t0` under what the turns add, with the part open ("reads `t0`
/// under what the turns add, and keeps nothing for it"). A step that
/// waits on it waits for the decision, or for a press (`kept_where_pressed`).
pub fn keeps(check: &mut Asking<'_, '_>, unknown: Unknown) -> Stopping<bool> {
    kept(check, unknown, false)
}

/// A step on the path that waits on `unknown`, pressed where paths meet
/// or where a statement decides for the rest of its block, and not by
/// the meeting of the head's own loop (`luminus_checker_tokens`,
/// `stages.rs`, `Boundary`): the press cannot wait for the decision, so
/// it keeps the part, as a step that cannot wait keeps what it reads, a
/// part at a log too. So a request in the body that asks the index at
/// the entry is answered where no call adds to the log, and where one
/// does, that call does not fit, LUS2001 there. Whether it was kept.
pub fn kept_where_pressed(check: &mut Asking<'_, '_>, unknown: Unknown) -> Stopping<bool> {
    kept(check, unknown, true)
}

/// Where a statement in the body of a loop ends that is no value of an
/// end of a path: a request of the search that waits on a part of a head
/// that waits, at a log, cannot wait past it, since its moves stand in
/// front of the statement and the rest of the block is read under them;
/// so the part is kept (`kept_where_pressed`). A value of an end of a path
/// waits instead for the meeting of the head (`luminus_checker_tokens`,
/// `stages.rs`, `Boundary::heads_since`), and so does a part an end that
/// left the statement waits on, a walk for which `ends` holds: the
/// statement ends after that end, on no path of it. Whether a part was
/// kept. O(the parts of the heads that wait, and the steps that wait on
/// them).
pub fn kept_where_requests_wait(
    check: &mut Asking<'_, '_>,
    ends: impl Fn(u32) -> bool,
) -> Stopping<bool> {
    let parts: Vec<Unknown> = check
        .asking
        .heads
        .iter()
        .filter(|head| head.opened.is_some() && head.decided.is_none() && head.body.is_some())
        .flat_map(|head| head.parts.iter())
        .filter(|part| part.log.is_some())
        .map(|part| part.unknown)
        .collect();
    let mut kept = false;
    for part in parts {
        use luminus_checker_state::unknowns::Waits;
        let unknowns = luminus_checker_state::checker::unknowns(check.checker);
        let mut next = unknowns.first_waiting(part);
        let (mut requested, mut ended) = (false, false);
        while let Some(step) = next {
            match unknowns.step(step).what {
                Waits::Tokens(_) => requested = true,
                Waits::Walk(walk) if ends(walk) => ended = true,
                Waits::Owed(..)
                | Waits::Walk(_)
                | Waits::Kind(_)
                | Waits::Stages { .. }
                | Waits::Done => {}
            }
            next = unknowns.next_waiting(step);
        }
        if requested && !ended {
            kept |= kept_where_pressed(check, part)?;
        }
    }
    Ok(kept)
}

/// `keeps`, and where `logs` asks it, a part at a log too.
fn kept(check: &mut Asking<'_, '_>, unknown: Unknown, logs: bool) -> Stopping<bool> {
    let found = check
        .asking
        .heads
        .iter()
        .enumerate()
        .find_map(|(head, at)| {
            let waits = at.opened.is_some() && at.decided.is_none() && at.body.is_some();
            let part = at
                .parts
                .iter()
                .position(|part| part.unknown == unknown && (logs || part.log.is_none()))?;
            waits.then_some((head, part))
        });
    match found {
        Some((head, part)) if check.checker.rules.writer().solution(unknown).is_none() => {
            let mark = check.checker.rules.converting().met_so_far();
            let kept = solve(check, head, part, Choice::Kept);
            check.checker.rules.converting().unmet_since(mark);
            kept
        }
        _ => Ok(false),
    }
}

/// What a content is (`Check::content_value`): `.Uninitialized` as none,
/// `.Initialized(v)` as `v`, nothing where it is no constructor. A step
/// that takes it apart reads it where it stands (`where_it_stands`); one
/// whose answer decides no part reads it as it stands. The one reader of
/// a content in the checker.
// tidy(decides check_content_value): the one reader of a content where a step stands
pub fn content_value(
    check: &mut Asking<'_, '_>,
    stands: crate::shapes::Stands,
    content: Value,
) -> Stopping<Option<Option<Value>>> {
    match stands {
        crate::shapes::Stands::AsItStands => Ok(check.typing().content_value(content)?),
        crate::shapes::Stands::WhereTheStepStands => {
            where_it_stands(check, |check| Ok(check.typing().content_value(content)?))
        }
    }
}

/// The value a content of type `Content(of)` holds where it is read as a
/// value: where nothing runs, where a local with an address is the
/// content of its cell (`language/theory.md`, Rules 1), and at a mend,
/// which reads the shell's content (`luminus_checker_tokens`, `mend.rs`).
/// The value of a content written `.Initialized(v)`, and of any other the
/// field `value` of a proof that it is full, `Full(content)`, which a hole
/// asks of the stages as the binder `full` of a read asks where code
/// runs, a hypothesis in scope or the decider of `Full`
/// (`language/proofs.md`, Contents). So whether a content is full has one
/// answer wherever it is read. None for a content `.Uninitialized`, which
/// holds no value.
pub fn full_value(
    check: &mut Asking<'_, '_>,
    node: Node,
    of: Value,
    content: Value,
) -> Stopping<Option<Value>> {
    match content_value(check, crate::shapes::Stands::WhereTheStepStands, content)? {
        Some(value) => Ok(value),
        None => {
            let full = check.checker.needed(
                luminus_names::role_table::Role::Full,
                luminus_checker_state::checker::node(node),
                "a content read as a value",
            )?;
            let full = crate::library::applied(check, full, &[of, content])?;
            let asked = check.typing().as_type(full)?;
            let hole = luminus_checker_state::unknowns::Purpose::Hole;
            let (_, proof) = crate::unify::unknown_at(check.checker(), asked, at_node(node), hole)?;
            let proof = check.typing().value(&proof)?;
            Ok(Some(check.typing().field_of(proof, 0)?))
        }
    }
}

/// The constructor a content holds at the cell of type `of`
/// (`Check::content_constructor`), read where the step stands
/// (`where_it_stands`): the one reader of it in the checker.
// tidy(decides content_constructor): the one reader of the constructor a content holds where a step
// stands
pub fn content_constructor(
    check: &mut Asking<'_, '_>,
    of: Value,
    content: Value,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    where_it_stands(check, |check| {
        Ok(check.typing().content_constructor(of, content)?)
    })
}

/// The constructor a shell keeps (`Check::kept_constructor`), read where
/// the step stands (`where_it_stands`).
// tidy(decides kept_constructor): the one reader of the constructor a shell keeps where a step
// stands
pub fn kept_constructor(
    check: &mut Asking<'_, '_>,
    kept: Value,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    where_it_stands(check, |check| Ok(check.typing().kept_constructor(kept)?))
}

/// The pieces of a cut of an access holding `content` (`Check::cut_pieces`),
/// read where the step stands (`where_it_stands`): the one reader of a
/// cut in the checker.
// tidy(decides cut_pieces): the one reader of a cut where a step stands
pub fn cut_pieces(
    check: &mut Asking<'_, '_>,
    of: Value,
    content: Value,
    constructor: Option<luminus_rules::terms::ConstructorNumber>,
    whole: bool,
) -> Stopping<Result<Vec<luminus_rules::Piece>, Refused>> {
    refusing_where_it_stands(check, |check| {
        check.typing().cut_pieces(of, content, constructor, whole)
    })
}

/// The pieces of a cut by field of a token through its instance of
/// `Divisible` (`Check::divided_pieces`), read where the step stands
/// (`where_it_stands`): the one reader of such a cut in the checker.
// tidy(decides divided_pieces): the one reader of a cut by `Divisible` where a step stands
pub fn divided_pieces(
    check: &mut Asking<'_, '_>,
    instance: Value,
    token: Value,
) -> Stopping<Result<luminus_rules::DividedPieces, Refused>> {
    refusing_where_it_stands(check, |check| {
        check.typing().divided_pieces(instance, token)
    })
}

/// Every part solved as `choices` say: the parts that could not be.
pub fn applied(
    check: &mut Asking<'_, '_>,
    head: usize,
    choices: &[Choice],
) -> Stopping<Vec<usize>> {
    let mut unsolved = Vec::new();
    for (part, &choice) in choices.iter().enumerate() {
        if !solve(check, head, part, choice)? {
            unsolved.push(part);
        }
    }
    Ok(unsolved)
}

/// The candidate after `choice` for a part.
pub fn next(asking: &AskingKept<'_>, head: usize, part: usize, choice: Choice) -> Choice {
    let follows = asking.heads[head].parts[part].follows.len();
    match choice {
        Choice::Kept if follows > 0 => Choice::Follows(0),
        Choice::Follows(at) if at + 1 < follows => Choice::Follows(at + 1),
        Choice::Fixed | Choice::Kept | Choice::Follows(_) | Choice::Opened(_) => {
            Choice::Opened(part as u32)
        }
    }
}

/// The number of a value through the view of its type.
pub fn number(
    check: &mut Asking<'_, '_>,
    view: crate::views::ViewOf,
    value: Value,
) -> Stopping<Value> {
    let callee = luminus_rules::Callee::Field(view.view, 0);
    Ok(crate::unify::applied(check, callee, &[value])?.0)
}

/// What the calls wait on solved, once the parts are: they are taken up.
pub fn opens(check: &mut Asking<'_, '_>, head: usize) -> Stopping<()> {
    let Some((binder, gate)) = check.asking.heads[head].opened else {
        return Ok(());
    };
    let node = check.asking.heads[head].node;
    let type_ = check.checker.rules.local_type(binder);
    luminus_checker_state::checker::where_entry_stands(check, (gate, Parts::Kept), |check| {
        let typed = check.checker.rules.writing().written_typed(type_)?;
        let fitted = check.checker.rules.writing().fill_unknown(gate, typed)?;
        crate::unify::fitted_at(check, fitted, at_node(node))
    })?
}

/// A part solved to what its choice makes it, a function of the binders
/// it is applied to, where the body stands: whether it could be.
fn solve(check: &mut Asking<'_, '_>, head: usize, part: usize, choice: Choice) -> Stopping<bool> {
    if choice == Choice::Fixed {
        return Ok(true);
    }
    let unknown = check.asking.heads[head].parts[part].unknown;
    let Some(value) = value_of(check, head, part, choice)? else {
        return Ok(false);
    };
    // The binders before the part's value: the written variables, the
    // opened binder and what is carried before it.
    let before =
        check.asking.heads[head].written.len() + 1 + check.asking.heads[head].parts[part].carried;
    let (Some(type_), Some(spine)) = (
        check.checker.rules.converting().entry_type(unknown),
        check.asking.heads[head]
            .body
            .as_ref()
            .and_then(|body| body.spine.get(..before).map(<[_]>::to_vec)),
    ) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let restricts = luminus_rules::Restricts::Nothing;
    Ok(
        match check
            .checker
            .rules
            .writing()
            .solve_to_spine(unknown, type_, &spine, value, restricts)?
            .answered_at(Juncture::PathsMeet)
        {
            Ok(Some(())) => true,
            // The decision is made where the paths meet (`language/
            // values.md`, The carried type): a candidate that cannot be
            // written there is none, and the part follows the next.
            Ok(None) | Err(Unwritten::OutOfScope | Unwritten::Occurs | Unwritten::OtherType) => {
                false
            }
            Err(Unwritten::Wrong(wrong)) => return Err(wrong.into()),
        },
    )
}

/// What a part is where the body stands, as its choice makes it: none
/// where it cannot be written there.
fn value_of(
    check: &mut Asking<'_, '_>,
    head: usize,
    part: usize,
    choice: Choice,
) -> Stopping<Option<Value>> {
    let (entry, type_) = {
        let part = &check.asking.heads[head].parts[part];
        (part.entry, part.type_)
    };
    let Some((rebinding, level, given, opened)) = check.asking.heads[head]
        .body
        .as_ref()
        .map(|body| (body.rebinding.clone(), body.level, body.given, body.opened))
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let typed = match choice {
        Choice::Kept => {
            match rebinding.written_of_type(check.checker, (entry, type_), level, given) {
                Ok(typed) => typed,
                // A bound passed refuses where it was met.
                Err(Stop::Refusal(refused))
                    if !matches!(
                        refused.refusal(),
                        luminus_checker_state::checker::Rejection::Wrong(
                            luminus_rules::Wrong::Bound(_)
                        )
                    ) =>
                {
                    return Ok(None);
                }
                Err(stop) => return Err(stop),
            }
        }
        Choice::Follows(at) => {
            let (_, outside, view) = check.asking.heads[head].parts[part].follows[at];
            let binder = rebinding.written(check.checker, outside, level, given)?;
            match view {
                None => binder,
                Some(view) => {
                    let binder = check.typing().value(&binder)?;
                    let number = number(check, view, binder)?;
                    check.checker.rules.writing().written_typed(number)?
                }
            }
        }
        Choice::Opened(field) => {
            let Some(binder) = opened else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            // A value, read where no use is counted: the part stands in
            // types.
            let field = check.typing().field_of(Value::local(binder), field)?;
            return Ok(Some(field));
        }
        Choice::Fixed => return Err(luminus_rules::Wrong::malformed().into()),
    };
    Ok(Some(check.typing().value(&typed)?))
}

/// The values of the parts on a path, the fields of the opened binder:
/// at a call, the value of each part that opens there, none where no
/// token answered, and of each other part its value at the entry, which
/// nothing reads and which is of its field's type whatever the call
/// gives; at the entry, where `path` is none, the entry's.
pub fn opened_values(
    asking: &AskingKept<'_>,
    head: usize,
    path: Option<usize>,
) -> Vec<Option<Value>> {
    let at = &asking.heads[head];
    (0..at.parts.len())
        .map(|part| {
            let opens = at
                .decided
                .as_ref()
                .is_none_or(|choices| matches!(choices[part], Choice::Opened(_)));
            match path {
                Some(path) if opens => at.paths[path].values[part],
                _ => Some(at.parts[part].entry),
            }
        })
        .collect()
}

/// The local that stands for one handed on where the walk is.
pub fn standing(check: &Checker<'_>, handed: Handed<'_>) -> Stopping<luminus_rules::Local> {
    standing_for(check, handed.origin)
}

/// The local that stands for an origin where the walk is.
pub fn standing_for(
    check: &Checker<'_>,
    origin: luminus_rules::Local,
) -> Stopping<luminus_rules::Local> {
    match check.scope.standing_for(origin) {
        Some((_, local)) => Ok(local),
        None => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// A step of a cast a search found with its proof: the part at `path`
/// of the type, of the type `of`, cast to `to` along `proof`, of the
/// `Equal` of the two in either order.
#[derive(Clone)]
pub struct Along {
    pub path: Vec<Step>,
    pub of: Value,
    pub to: Value,
    pub proof: Value,
}

/// A local a part in work hands on, as a binder of its join point or
/// its label and as a field of its result: the local it stands for,
/// which finds what stands for it where the walk is
/// (`Scope::standing_for`), and the name the source reads it by, where one
/// does. A local with no name, or whose name a later binder hides, is
/// handed as any other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Handed<'s> {
    pub origin: luminus_rules::Local,
    pub name: Option<&'s str>,
    /// A token the search may take inside, read by a name or not, which
    /// a call and an end ask of the search.
    pub token: bool,
    /// The value of the cell at the address `origin`, which a loop
    /// writes: an erased binder with no name, which the access to the
    /// cell, handed on after it, holds (`with_cells`).
    pub cell: bool,
}

/// The local a name is bound to where the walk stands, and how many
/// binders stand outside it: none where the name is not in scope. A
/// scope lookup: what the name is bound to now is the answer.
pub fn local_of(
    scope: &luminus_checker_state::scope::Scope<'_>,
    name: &str,
) -> Option<(luminus_rules::Local, usize)> {
    let depth = scope.find_depth(name)?;
    let entry = scope.find(name)?;
    Some((scope.binders()[entry.binder as usize].local, depth))
}

/// The locals that the binders of a join point, or the fields of a
/// part's result, stand for, in their order: a type of the scope outside
/// written under those binders names each binder in place of the local
/// it stands for, as what is read under them does. It is the one writer
/// of a join point's types, so that none is written over a local its
/// binder rebinds: the body of a loop reads the binder, and a type over
/// the local outside would be another type.
#[derive(Clone)]
pub struct Rebinding {
    locals: Vec<Option<luminus_rules::Local>>,
}

/// A level of the writer: how many binders its builder had open, where a
/// binder written next stands. It is the writer's, never the depth of the
/// scope of the walk, which can stand a binder short of it, where a join
/// point is bound in the writer and not entered in the scope yet. Only
/// the writer gives one (`now`), so the one cannot be passed where the
/// other is asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriterLevel(luminus_rules::terms::Depth);

impl WriterLevel {
    /// The level of the binder the writer opens next.
    pub fn now(check: &Asking<'_, '_>) -> Self {
        Self(check.checker.rules.writer().depth())
    }

    /// The level `binders` binders further in.
    pub fn after(self, binders: usize) -> Self {
        Self(self.0.deeper(binders as u32))
    }

    /// The binder the writer opens at this level.
    pub fn get(self) -> luminus_rules::terms::BinderLevel {
        self.0.next_binder()
    }
}

impl Rebinding {
    /// The binders stand for these locals, in order, none where a binder
    /// stands for no local.
    pub fn standing_for(locals: Vec<Option<luminus_rules::Local>>) -> Self {
        Self { locals }
    }

    /// The locals the names written are bound to where the walk
    /// stands, then none for the value where `value`, then those that
    /// stand for what is carried.
    pub fn of(
        check: &Checker<'_>,
        written: &[&str],
        value: bool,
        carried: &[Handed<'_>],
    ) -> Stopping<Self> {
        let mut locals: Vec<Option<luminus_rules::Local>> = written
            .iter()
            .map(|name| local_of(&check.scope, name).map(|(local, _)| local))
            .collect();
        if value {
            locals.push(None);
        }
        for &handed in carried {
            locals.push(match handed.cell {
                true => None,
                false => Some(standing(check, handed)?),
            });
        }
        Ok(Self { locals })
    }

    /// The same binders, the first `count` of which stand for no local:
    /// a type read under them keeps the locals those stood for. O(the
    /// binders).
    #[must_use]
    pub fn leaving_the_first(&self, count: usize) -> Self {
        let mut locals = self.locals.clone();
        for local in locals.iter_mut().take(count) {
            *local = None;
        }
        Self { locals }
    }

    /// The local the binder at `position` stands for, none where it
    /// stands for no local.
    pub fn stood_for(&self, position: usize) -> Option<luminus_rules::Local> {
        self.locals.get(position).copied().flatten()
    }

    /// A type of the scope outside, written where the first `open`
    /// binders are open, the first at `level` of the writer.
    pub fn written(
        &self,
        check: &mut Checker<'_>,
        type_: Value,
        level: WriterLevel,
        open: usize,
    ) -> Stopping<Typed> {
        let naming = self.naming(level, open);
        Ok(check.rules.writing().written_typed_naming(type_, &naming)?)
    }

    /// A value of the scope outside, of type `type_` there, written as
    /// `written` writes a type: a function or a tuple is checked against
    /// `type_` written so, since the rules find the type of neither.
    fn written_of_type(
        &self,
        check: &mut Checker<'_>,
        (value, type_): (Value, Value),
        level: WriterLevel,
        open: usize,
    ) -> Stopping<Typed> {
        let naming = self.naming(level, open);
        let expected = check.rules.writing().written_typed_naming(type_, &naming)?;
        let expected = check.typing().value(&expected)?;
        Ok(check
            .rules
            .writing()
            .written_naming_of_type(value, &naming, expected)?)
    }

    /// Each local a binder of the first `open` stands for, with the
    /// binder at its level, the first at `level`.
    fn naming(
        &self,
        level: WriterLevel,
        open: usize,
    ) -> Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> {
        self.locals[..open.min(self.locals.len())]
            .iter()
            .enumerate()
            .filter_map(|(position, local)| local.map(|local| (local, level.after(position).get())))
            .collect()
    }

    /// A type of the scope outside as it reads where every binder is
    /// open, the first at `level` of the writer.
    pub fn read(
        &self,
        check: &mut Asking<'_, '_>,
        type_: Value,
        level: WriterLevel,
    ) -> Stopping<Value> {
        let typed = self.written(check.checker, type_, level, self.locals.len())?;
        Ok(check.typing().value(&typed)?)
    }
}
