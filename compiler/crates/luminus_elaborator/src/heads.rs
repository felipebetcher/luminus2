//! The head of a loop, where its entry and its calls meet
//! (`language/values.md`, `loop`, The carried type;
//! `language/syntax.md`, Where paths meet).
//!
//! **The parts.** A value used once that a loop carries, whose type is a
//! former called on arguments, is typed at the head of a turn as that
//! former called on one unknown for each argument, made in the join
//! point's telescope where its binder stands (`loops.rs`, `signature`).
//! The join point has one more binder, erased, after its written
//! variables: the opened parts, whose type is an unknown solved, once the
//! body is walked, to the tuple of their types, as a lambda's environment
//! is (`environment.rs`).
//!
//! **Logs** (`language/syntax.md`, Where paths meet, Logs). An argument
//! that is a log of the token's former is `join(t0, E)` at the head, `t0`
//! the index at the entry and the part `E` what the turns added, since a
//! log only grows (`loops.rs`, `Parted::argument_of`): so a step that reads
//! the index reads the entry's under the part, and no step keeps the part
//! for reading `t0`. The value of `E` at the entry is the unit, and at
//! each call the call's index with `t0` taken off, as it stands
//! (`log_entries::taken_off`, `grown`); the token the entry and each call
//! give is cast along the laws that took it (`Answered`, `entry_casts`).
//! A call whose index does not hold `t0` so is LUS2001 there. `E` is then
//! decided as any part.
//!
//! **One walk.** The body is walked once with the parts as unknowns. A
//! step that compares a part with a value fixes it to that value, as any
//! unknown is fixed; a step that must read a part it cannot fix waits on
//! it. A call of the loop is a path: it reads which token answers each
//! part's token there, as an end of a `match` does (`meetings.rs`): the
//! binder itself where no use on the path spent it, else the live token
//! of its former that keeps the most of its type. Its arguments are the
//! path's values of the parts. The call then waits on the type of the
//! opened parts (`walk.rs`, `Step::Turn`).
//!
//! **The decision.** Once the body is walked, each part no step fixed is
//! decided over the paths: kept, the value at the entry; else following a
//! written variable whose value at the entry it is, or the number of one
//! through the view of its type, in the order of their bindings; else
//! opened. Each part starts at its first candidate. A round compares, at
//! every call, each part not opened with what its candidate is there, the
//! value at the entry or the variable read over the current values, by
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
//! kernel checks against its telescope as it checks any call.
//!
//! **A step that cannot wait.** A step that takes a value apart where it
//! stands, as a read of a cell takes apart the equation of what it read,
//! has the rest of its block read under what it takes apart, so it cannot
//! wait for the decision (`language/values.md`, `loop`, The carried type).
//! A part it reads is kept there, the strongest candidate, and the
//! decision leaves it so: a call that gives it another value does not fit
//! its join point, LUS2001 at the call. Such a step reads through one door,
//! whatever it reads. A comparison as it stands is the door itself: the
//! kernel answers it equal, apart, or with the unknowns it waits on
//! (`AsItStands`), and the elaborator's one reader of that answer,
//! `Elaborator::converts_as_it_stands`, keeps each part those unknowns
//! reach and compares again (`compared_where_it_stands`). So no step
//! takes "not decided yet" for "apart": the two-valued comparison is the
//! kernel's own (`pub(crate)`), and the one that counts a part as
//! differing, `converts_with_parts_open`, is asked only where a part that
//! differs opens or a goal is read (`luminus_cli/tests/structure.rs`,
//! `DECIDERS`). The search cannot wait instead: its moves stand in front
//! of its statement and the rest of the body is read under them, while a
//! part is decided once the whole body is walked. Only the comparison is
//! asked again, and it keeps nothing where it answers no. Any other
//! reading reads through `where_it_stands`: the kernel notes each unknown
//! a reading meets unsolved where a rule needs its value (`Region::met`),
//! so the door keeps what the answer rested on before it is used, and the
//! parts that an unknown it rested on waits for through a comparison. A
//! reading of a kernel's rule that takes a value apart is the one reader
//! of its question (`DECIDERS`); a reading that refuses for an unknown
//! rested on it (`refusing_where_it_stands`), and a rule of the kernel
//! whose premises are parts, which reads a part before it takes it,
//! rests where that reading meets an unknown, and its one driver keeps
//! what it met here (`kept_where_read`, `parts.rs`). The search keeps a
//! token whose address starts from a part under no root
//! (`addresses::Root::Waiting`), so the address is read only where a
//! search at an address compares with it. A fact of tokens reads a
//! carried token as it stands and keeps nothing: where its part waits,
//! the goal waits on it (`token_facts.rs`, In a loop). The rewrite `through-loop` of the
//! test of meetings carries every token of every program with parts. A part is solved by no solution that makes an
//! unknown beside it, which nothing would decide (`Restricts::Nothing`):
//! that pair waits, and the door keeps the part.
//!
//! Time: for each round, O(the calls times the parts) comparisons, each
//! a conversion or a decided goal; at most the parts times (the written
//! variables + 2) rounds. Space: for each call, a value for each part. A
//! comparison where a step stands: one, and one more for each part it
//! keeps.

use luminus_kernel::{AsItStands, Value};
use luminus_syntax::Node;
use luminus_terms::Read as _;
use luminus_terms::Unknown;

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::loops::Handed;
use crate::writes::{Rebinding, WriterLevel};

/// The head of a loop in work or decided, by its place among
/// `Elaboration::heads`.
pub(crate) struct Head<'s> {
    node: Node,
    /// The join point, and what its calls give before the opened parts
    /// and after them.
    pub(crate) join: luminus_kernel::Local,
    pub(crate) written: Vec<&'s str>,
    pub(crate) carried: Vec<Handed<'s>>,
    /// The binder of the parts, as the signature holds it, and what the
    /// calls wait on, an unknown type the decision solves.
    opened: Option<(luminus_kernel::Local, Unknown)>,
    parts: Vec<Part<'s>>,
    paths: Vec<Path>,
    /// For each part, where the decision left it; none before it.
    decided: Option<Vec<Choice>>,
    body: Option<Body>,
}

/// The written variables a part's value at the entry is, as `Part`
/// holds them.
pub(crate) type Follows<'s> = Vec<(&'s str, Value, Option<crate::views::ViewOf>)>;

/// A part of the type of a value the loop carries.
pub(crate) struct Part<'s> {
    /// Which value carried, by its place, and which argument of its type.
    pub(crate) carried: usize,
    pub(crate) argument: u32,
    pub(crate) unknown: Unknown,
    /// Its type, as the telescope reads it where the binder stands.
    pub(crate) type_: Value,
    /// Its value at the entry, in the scope around the loop.
    pub(crate) entry: Value,
    /// The written variables whose value at the entry it is, in the order
    /// of their bindings: the name, the local around the loop, and the view
    /// of its type where its number is the part.
    pub(crate) follows: Follows<'s>,
    /// Where the argument is a log of the token's former, the log and its
    /// index at the entry, `t0`: the argument is `join(t0, part)`, the part
    /// what the turns added, the unit at the entry, and at each call its
    /// index taken `t0` off.
    pub(crate) log: Option<LogStart>,
}

/// A log of a value carried and its index at the entry, `t0`.
pub(crate) type LogStart = (crate::log_entries::Log, Value);

/// The body of the loop as the decision reads it: how the scope around
/// reads over its binders (the binders a call gives, the first at
/// `level`), and the binders each part is a function of, the written
/// variables and the opened binder.
struct Body {
    rebinding: Rebinding,
    level: WriterLevel,
    given: usize,
    spine: Vec<luminus_kernel::Local>,
}

/// A call of the loop: where it stood, by the unknown that stands for
/// it, and the value of each part there, none where no token answers.
struct Path {
    at: Option<Unknown>,
    /// The token that answers each value carried with parts, by its place,
    /// with the casts that show its index at each log is `join(t0, part)`.
    answers: Vec<Answered>,
    values: Vec<Option<Value>>,
    /// The type of each part's place at the call, read over the token's
    /// own arguments before it.
    types: Vec<Option<Value>>,
}

/// The token that answers a value carried with parts on a path: the
/// value's place, the token, and the casts along a log's laws that make
/// its type the binder's (`log_entries::taken_off`), none where every step
/// converts.
pub(crate) type Answered = (usize, crate::tokens::Held, Vec<crate::casts::Along>);

/// What a part is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Choice {
    /// A step fixed it.
    Fixed,
    Kept,
    /// It follows the written variable of its `follows` at this place.
    Follows(usize),
    /// It is the field of this place of the opened binder.
    Opened(u32),
}

impl<'s> Head<'s> {
    pub(crate) fn new(
        node: Node,
        (join, written, carried): (luminus_kernel::Local, Vec<&'s str>, Vec<Handed<'s>>),
        opened: Option<(luminus_kernel::Local, Unknown)>,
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
/// binders each part is a function of.
pub(crate) fn enters(
    check: &mut Elaborator<'_>,
    head: usize,
    (rebinding, level, given): (Rebinding, WriterLevel, usize),
    binders: &[Value],
) {
    let spine = binders
        .iter()
        .filter_map(|binder| match binder {
            Value::Local(local) => Some(*local),
            _ => None,
        })
        .collect();
    check.elaboration.heads[head].body = Some(Body {
        rebinding,
        level,
        given,
        spine,
    });
}

/// Whether a head has parts the decision has not decided yet: a call of
/// its loop then waits.
pub(crate) fn waits(check: &Elaborator<'_>, head: usize) -> bool {
    let at = &check.elaboration.heads[head];
    at.opened.is_some() && at.decided.is_none()
}

/// The unknown a call of the loop waits on: the type of the opened parts.
pub(crate) fn waited_on(check: &Elaborator<'_>, head: usize) -> Option<Unknown> {
    check.elaboration.heads[head]
        .opened
        .map(|(_, unknown)| unknown)
}

/// A call of the loop at `node`, a path of its head: which token answers
/// each value carried that has parts, and the value of each part there,
/// LUS2001 where an index at a log does not hold the entry's. The answer
/// is the path's place; where the call stands is told once it
/// waits (`stands`).
pub(crate) fn path(check: &mut Elaborator<'_>, node: Node, head: usize) -> Elab<usize> {
    // What the path leaves is read here, so a request on it that waits
    // is answered first (`tokens/waiting.rs`, `pressed`).
    crate::tokens::pressed(check)?;
    let carried: Vec<(usize, Handed<'_>)> = {
        let head = &check.elaboration.heads[head];
        let mut seen: Vec<usize> = head.parts.iter().map(|part| part.carried).collect();
        seen.dedup();
        seen.into_iter().map(|at| (at, head.carried[at])).collect()
    };
    let mut answers: Vec<(usize, Option<crate::tokens::Held>)> = Vec::new();
    let mut taken: Vec<crate::tokens::Held> = Vec::new();
    for (index, handed) in carried {
        let held = answering(check, handed, &taken)?;
        if let Some(held) = &held {
            taken.push(held.clone());
        }
        answers.push((index, held));
    }
    let parts: Vec<(usize, u32, Option<LogStart>)> = check.elaboration.heads[head]
        .parts
        .iter()
        .map(|part| (part.carried, part.argument, part.log))
        .collect();
    let mut values = Vec::with_capacity(parts.len());
    let mut types = Vec::with_capacity(parts.len());
    let mut casts: Vec<(usize, Vec<crate::casts::Along>)> = Vec::new();
    for (carried, argument, log) in parts {
        let held = answers
            .iter()
            .find(|(index, _)| *index == carried)
            .and_then(|(_, held)| held.as_ref());
        let at = match held {
            Some(held) => crate::meetings::part_at(check, held.type_, &[argument])?,
            None => None,
        };
        types.push(at.map(|(_, type_)| type_));
        values.push(match (at, log) {
            (Some((index, _)), Some((log, start))) => {
                let Some(taken) = grown(check, (&log, start), index, argument)? else {
                    let at = at_node(node);
                    return Err(crate::log_entries::not_held(check, at, (index, start)));
                };
                casts.push((carried, taken.steps));
                Some(taken.entry)
            }
            (at, _) => at.map(|(value, _)| value),
        });
    }
    let paths = &mut check.elaboration.heads[head].paths;
    let answers = answers
        .into_iter()
        .filter_map(|(index, held)| {
            let held = held?;
            let steps = casts
                .iter()
                .filter(|(of, _)| *of == index)
                .flat_map(|(_, steps)| steps.iter().cloned())
                .collect();
            Some((index, held, steps))
        })
        .collect();
    paths.push(Path {
        at: None,
        answers,
        values,
        types,
    });
    Ok(paths.len() - 1)
}

/// What a path's index at a log added to the index at the entry, as it
/// stands (`log_entries::taken_off`): the head decides the part by it.
fn grown(
    check: &mut Elaborator<'_>,
    (log, start): (&crate::log_entries::Log, Value),
    index: Value,
    argument: u32,
) -> Elab<Option<crate::log_entries::Taken>> {
    let path = [
        luminus_kernel::Step::Unfold,
        luminus_kernel::Step::Argument(argument),
    ];
    let stands = crate::shapes::Stands::AsItStands;
    crate::log_entries::taken_off(check, stands, log, start, (index, &path))
}

/// The token that answered each value carried with parts on a path, by
/// the value's place: the call gives it, cast along a log's laws, and
/// where its type is proved the binder's (`expression::checked`).
pub(crate) fn answers(check: &Elaborator<'_>, head: usize, path: usize) -> Vec<Answered> {
    check.elaboration.heads[head].paths[path].answers.clone()
}

/// What the entry gives each value carried with a log, as a call does: the
/// casts that show the index there, `t0`, is `join(t0, unit)`, where that
/// does not convert (`log_entries::taken_off`).
pub(crate) fn entry_casts(
    check: &mut Elaborator<'_>,
    head: usize,
) -> Elab<Vec<(usize, Vec<crate::casts::Along>)>> {
    let parts: Vec<(usize, u32, Option<LogStart>)> = check.elaboration.heads[head]
        .parts
        .iter()
        .map(|part| (part.carried, part.argument, part.log))
        .collect();
    let mut casts = Vec::new();
    for (carried, argument, log) in parts {
        let Some((log, start)) = log else {
            continue;
        };
        if let Some(taken) = grown(check, (&log, start), start, argument)?
            && !taken.steps.is_empty()
        {
            casts.push((carried, taken.steps));
        }
    }
    Ok(casts)
}

/// Where a path's call stands: the unknown that stands for it, which
/// waits on the head.
pub(crate) fn stands(check: &mut Elaborator<'_>, head: usize, path: usize, at: Unknown) {
    check.elaboration.heads[head].paths[path].at = Some(at);
}

/// The token that answers a value carried at a call, as at an end of a
/// `match`: the binder where no use on the path spent it, else the live
/// token of its former, not taken already, that keeps the most of the
/// binder's type. None where none does, or two keep as much: the call
/// says it when it is taken up.
fn answering(
    check: &mut Elaborator<'_>,
    handed: Handed<'_>,
    taken: &[crate::tokens::Held],
) -> Elab<Option<crate::tokens::Held>> {
    let local = crate::loops::standing(check, handed)?;
    let type_ = check.local_type(local);
    if crate::tokens::index::spent(check, local, &[]).is_none() {
        return Ok(Some(crate::tokens::Held {
            local,
            path: Vec::new(),
            type_,
        }));
    }
    crate::meetings::keeping_most(check, type_, taken)
}

/// Decides the head once the body is walked, solves its parts, and wakes
/// the calls that wait on it.
pub(crate) fn decide(check: &mut Elaborator<'_>, head: usize) -> Elab<()> {
    if !waits(check, head) {
        return Ok(());
    }
    let count = check.elaboration.heads[head].parts.len();
    let mut choices: Vec<Choice> = (0..count)
        .map(|part| {
            let unknown = check.elaboration.heads[head].parts[part].unknown;
            match check.writer().solution(unknown).is_some() {
                true => Choice::Fixed,
                false => Choice::Kept,
            }
        })
        .collect();
    // Rounds, each moving every part that fails at a call one candidate
    // down, until none fails.
    loop {
        let failing = failing(check, head, &choices)?;
        if failing.is_empty() {
            break;
        }
        for part in failing {
            choices[part] = next(check, head, part, choices[part]);
        }
    }
    // What the solutions wake, the calls first, is taken up here, held or
    // not, before the join point's function ends.
    let woken = crate::unknowns::woken_so_far(check);
    let unsolved = applied(check, head, &choices)?;
    if !unsolved.is_empty() {
        return Err(luminus_kernel::Wrong::Malformed.into());
    }
    opens(check, head)?;
    check.elaboration.heads[head].decided = Some(choices);
    crate::unify::part_ends(check, woken)?;
    Ok(())
}

/// A head read where a call of its loop that comes back stands
/// (`loops.rs`, `comes_back`): the call gives the loop's result there,
/// which reads every part, so each part is kept, as a step that cannot
/// wait keeps what it reads, and the head is decided over the paths
/// walked so far. A call walked before that gives a part another value
/// does not fit its join point, LUS2001 at that call.
pub(crate) fn decided_where_read(check: &mut Elaborator<'_>, head: usize) -> Elab<()> {
    if !waits(check, head) {
        return Ok(());
    }
    let parts: Vec<Unknown> = check.elaboration.heads[head]
        .parts
        .iter()
        .map(|part| part.unknown)
        .collect();
    for unknown in parts {
        keeps(check, unknown)?;
    }
    decide(check, head)
}

/// A reading by a step that cannot wait, the one door through which such
/// a step reads (`language/values.md`, The carried type): `read` runs,
/// and each part of a head that waits that it met unsolved, by the
/// kernel's one record of what a reading met (`Check::rested_on`), is
/// kept, its value at the entry, and `read` runs again, until it meets
/// none that can be kept. So whatever `read` reads, a part it rested on
/// is kept before its answer is used. `read` writes nothing: it may run
/// again. A part kept so where it cannot be written in the body is left
/// for the step to say.
/// Time: the cost of `read` once, and again for each round that keeps
/// a part, at most the parts of the heads that wait.
pub(crate) fn where_it_stands<'s, T>(
    check: &mut Elaborator<'s>,
    mut read: impl FnMut(&mut Elaborator<'s>) -> Elab<T>,
) -> Elab<T> {
    loop {
        let start = check.reading_starts();
        let answer = read(check);
        if !any_waits(check) {
            return answer;
        }
        let mut rested = check.rested_on(start);
        // A reading that refuses for an unknown rested on it.
        if let Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(on))) = &answer
            && !rested.contains(on)
        {
            rested.push(*on);
        }
        if !kept_rested(check, &rested)? {
            return answer;
        }
    }
}

/// `where_it_stands` of a reading of the kernel that answers its refusal:
/// a refusal for an unknown is what the reading rested on, as through the
/// door, and where it reaches no part to keep it is the answer, as any
/// other refusal. Time: as `where_it_stands`.
pub(crate) fn refusing_where_it_stands<'s, T>(
    check: &mut Elaborator<'s>,
    mut read: impl FnMut(&mut Elaborator<'s>) -> Result<T, luminus_kernel::Refusal>,
) -> Elab<Result<T, luminus_kernel::Refusal>> {
    let answer = where_it_stands(check, |check| match read(check) {
        Err(luminus_kernel::Refusal::Stuck(on)) => {
            Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(on)))
        }
        answer => Ok(answer),
    });
    match answer {
        Err(Stop::Refusal(refusal @ luminus_kernel::Refusal::Stuck(_))) => Ok(Err(refusal)),
        answer => answer,
    }
}

/// A rule of the kernel that cannot wait read a part where its step
/// stands and met the unknowns `met` (`luminus_kernel`, `PartStep::Rests`):
/// each part of a head that waits that they reach is kept, as through
/// `where_it_stands`, and the answer is whether any was, so the rule
/// reads again. O(what `rested_parts` costs), once a round.
pub(crate) fn kept_where_read(check: &mut Elaborator<'_>, met: &[Unknown]) -> Elab<bool> {
    if !any_waits(check) {
        return Ok(false);
    }
    kept_rested(check, met)
}

/// Whether a part of a token is the whole (`Check::is_whole`), read where
/// the step stands: a part of a loop's head the comparison waits on is
/// kept, and compared again. Where it waits on an unknown no part
/// reaches, the part is not known to be the whole, and is read so. The
/// one reader of it in the elaborator (`luminus_cli/tests/structure.rs`).
pub(crate) fn is_whole(check: &mut Elaborator<'_>, token: Value, part: Value) -> Elab<bool> {
    match where_it_stands(check, |check| Ok(check.is_whole(token, part)?)) {
        Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(_))) => Ok(false),
        answer => answer,
    }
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
fn compared_where_it_stands(
    check: &mut Elaborator<'_>,
    compare: impl Fn(&mut Elaborator<'_>) -> Result<AsItStands, luminus_kernel::Wrong>,
) -> Elab<bool> {
    loop {
        match compare(check)? {
            AsItStands::Equal => return Ok(true),
            AsItStands::Apart => return Ok(false),
            AsItStands::Waits(on) => {
                if !any_waits(check) || !kept_rested(check, &on)? {
                    return Ok(false);
                }
            }
        }
    }
}

impl Elaborator<'_> {
    /// Whether two values convert as they stand, where the step stands:
    /// the one comparison as they stand of the elaborator, which keeps a
    /// part of a loop's head the answer would rest on
    /// (`compared_where_it_stands`).
    pub(crate) fn converts_as_it_stands(&mut self, left: Value, right: Value) -> Elab<bool> {
        compared_where_it_stands(self, |check| check.check.compared_as_it_stands(left, right))
    }

    /// `converts_as_it_stands` with their levels aside: whether they are
    /// one shape, as the sides of an equation are read.
    pub(crate) fn converts_levels_aside(&mut self, left: Value, right: Value) -> Elab<bool> {
        compared_where_it_stands(self, |check| check.check.compared_levels_aside(left, right))
    }

    /// Whether two values convert as they stand, where a part of a loop's
    /// head not decided yet counts as differing: the question of a
    /// meeting and of a head's decision, where a part that differs opens,
    /// and of the reading of a goal, where a leaf apart proves less. No
    /// part is kept, and no is the answer that holds whatever the part
    /// becomes. Only those ask it (`luminus_cli/tests/structure.rs`,
    /// `DECIDERS`).
    pub(crate) fn converts_with_parts_open(&mut self, left: Value, right: Value) -> Elab<bool> {
        Ok(self.check.compared_as_it_stands(left, right)? == AsItStands::Equal)
    }
}

/// Whether a head waits: its parts are unknowns not decided yet.
fn any_waits(check: &Elaborator<'_>) -> bool {
    check
        .elaboration
        .heads
        .iter()
        .any(|head| head.opened.is_some() && head.decided.is_none())
}

/// Keeps each part of a head that waits that the unknowns `met` reach
/// (`rested_parts`), and takes up what waits on the unknowns on the way,
/// held or not: the step cannot wait, so what it rests on is taken up
/// here, as where a part meets its type. Whether any part was kept.
fn kept_rested(check: &mut Elaborator<'_>, met: &[Unknown]) -> Elab<bool> {
    let (parts, through) = rested_parts(check, met)?;
    let mark = crate::unknowns::woken_so_far(check);
    let mut kept = false;
    for part in parts {
        kept |= keeps(check, part)?;
    }
    if !kept {
        return Ok(false);
    }
    for unknown in through {
        crate::elaboration::unknowns(check).wake(unknown);
    }
    crate::unify::part_ends(check, mark)?;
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
fn rested_parts(check: &mut Elaborator<'_>, met: &[Unknown]) -> Elab<(Vec<Unknown>, Vec<Unknown>)> {
    let parts: Vec<Unknown> = check
        .elaboration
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
    for (on, found, expected) in crate::elaboration::unknowns(check).comparisons_waiting(from) {
        let mut held = check.unknowns_held(found)?;
        held.extend(check.unknowns_held(expected)?);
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

/// Whether `local` is the binder of the opened parts of a head, as its
/// signature or its body holds it.
pub(crate) fn is_opened_binder(check: &Elaborator<'_>, local: luminus_kernel::Local) -> bool {
    check.elaboration.heads.iter().any(|head| {
        head.opened.is_some_and(|(binder, _)| binder == local)
            || head
                .body
                .as_ref()
                .is_some_and(|body| body.spine.last() == Some(&local))
    })
}

/// The part of a head that waits which a value waits on at its head,
/// where it is one: what a reading as it stands rests on, and a step
/// where it stands keeps (`where_it_stands`). The one reader of whether
/// a value is a part not decided yet, which the search keeps a token
/// under (`addresses::key`, `unify.rs`, `Term`) and the facts of tokens
/// wait on (`token_facts.rs`). O(a weak head and the parts of the heads
/// that wait).
pub(crate) fn waiting_on_part(check: &mut Elaborator<'_>, value: Value) -> Elab<Option<Unknown>> {
    Ok(check
        .waits_on(value)?
        .filter(|&unknown| waiting_part(check, unknown)))
}

/// Whether `unknown` is a part of a head that waits.
pub(crate) fn waiting_part(check: &Elaborator<'_>, unknown: Unknown) -> bool {
    check.elaboration.heads.iter().any(|head| {
        head.opened.is_some()
            && head.decided.is_none()
            && head.parts.iter().any(|part| part.unknown == unknown)
    })
}

/// A step that cannot wait met `unknown` (`where_it_stands`): where it is
/// a part of a head that waits, it is kept, and the answer is whether it
/// was.
fn keeps(check: &mut Elaborator<'_>, unknown: Unknown) -> Elab<bool> {
    let found = check
        .elaboration
        .heads
        .iter()
        .enumerate()
        .find_map(|(head, at)| {
            let waits = at.opened.is_some() && at.decided.is_none();
            let part = at.parts.iter().position(|part| part.unknown == unknown)?;
            waits.then_some((head, part))
        });
    match found {
        Some((head, part)) if check.writer().solution(unknown).is_none() => {
            solve(check, head, part, Choice::Kept)
        }
        _ => Ok(false),
    }
}

/// What a content is (`Check::content_value`): `.Uninitialized` as none,
/// `.Initialized(v)` as `v`, nothing where it is no constructor. A step
/// that takes it apart reads it where it stands (`where_it_stands`); one
/// whose answer decides no part reads it as it stands. The one reader of
/// a content in the elaborator (`luminus_cli/tests/structure.rs`).
pub(crate) fn content_value(
    check: &mut Elaborator<'_>,
    stands: crate::shapes::Stands,
    content: Value,
) -> Elab<Option<Option<Value>>> {
    match stands {
        crate::shapes::Stands::AsItStands => Ok(check.content_value(content)?),
        crate::shapes::Stands::WhereTheStepStands => {
            where_it_stands(check, |check| Ok(check.content_value(content)?))
        }
    }
}

/// The constructor a content holds at the cell of type `of`
/// (`Check::content_constructor`), read where the step stands
/// (`where_it_stands`): the one reader of it in the elaborator.
pub(crate) fn content_constructor(
    check: &mut Elaborator<'_>,
    of: Value,
    content: Value,
) -> Elab<Option<u32>> {
    where_it_stands(check, |check| Ok(check.content_constructor(of, content)?))
}

/// The constructor a shell keeps (`Check::kept_constructor`), read where
/// the step stands (`where_it_stands`).
pub(crate) fn kept_constructor(check: &mut Elaborator<'_>, kept: Value) -> Elab<Option<u32>> {
    where_it_stands(check, |check| Ok(check.kept_constructor(kept)?))
}

/// The pieces of a cut of an access holding `content` (`Check::cut_pieces`),
/// read where the step stands (`where_it_stands`): the one reader of a
/// cut in the elaborator (`luminus_cli/tests/structure.rs`).
pub(crate) fn cut_pieces(
    check: &mut Elaborator<'_>,
    of: Value,
    content: Value,
    constructor: Option<u32>,
    whole: bool,
) -> Elab<Result<Vec<luminus_kernel::Piece>, luminus_kernel::Refusal>> {
    refusing_where_it_stands(check, |check| {
        check.cut_pieces(of, content, constructor, whole)
    })
}

/// The pieces of a cut by field of a token through its instance of
/// `Divisible` (`Check::divided_pieces`), read where the step stands
/// (`where_it_stands`): the one reader of such a cut in the elaborator.
pub(crate) fn divided_pieces(
    check: &mut Elaborator<'_>,
    instance: Value,
    token: Value,
) -> Elab<Result<luminus_kernel::DividedPieces, luminus_kernel::Refusal>> {
    refusing_where_it_stands(check, |check| check.divided_pieces(instance, token))
}

/// Every part solved as `choices` say: the parts that could not be.
fn applied(check: &mut Elaborator<'_>, head: usize, choices: &[Choice]) -> Elab<Vec<usize>> {
    let mut unsolved = Vec::new();
    for (part, &choice) in choices.iter().enumerate() {
        if !solve(check, head, part, choice)? {
            unsolved.push(part);
        }
    }
    Ok(unsolved)
}

/// The candidate after `choice` for a part.
fn next(check: &Elaborator<'_>, head: usize, part: usize, choice: Choice) -> Choice {
    let follows = check.elaboration.heads[head].parts[part].follows.len();
    match choice {
        Choice::Kept if follows > 0 => Choice::Follows(0),
        Choice::Follows(at) if at + 1 < follows => Choice::Follows(at + 1),
        _ => Choice::Opened(part as u32),
    }
}

/// The parts that fail at some call with every part solved to its
/// candidate, in an attempt given up.
fn failing(check: &mut Elaborator<'_>, head: usize, choices: &[Choice]) -> Elab<Vec<usize>> {
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        let mut failing = applied(check, head, choices)?;
        let paths = check.elaboration.heads[head].paths.len();
        for path in 0..paths {
            let Some(at) = check.elaboration.heads[head].paths[path].at else {
                continue;
            };
            let there = surroundings(check, at);
            let failed = crate::elaboration::elsewhere(check, there, |check| {
                let mut failed = Vec::new();
                for (part, &choice) in choices.iter().enumerate() {
                    if !matches!(choice, Choice::Kept | Choice::Follows(_)) {
                        continue;
                    }
                    if !holds(check, head, (path, part), choice)? {
                        failed.push(part);
                    }
                }
                Ok::<_, Stop>(failed)
            })?;
            failing.extend(failed);
        }
        failing.sort_unstable();
        failing.dedup();
        Ok(Tried::<(), Vec<usize>>::GivenUp(failing))
    })?;
    match tried {
        Tried::GivenUp(failing) => Ok(failing),
        Tried::Kept(()) => Ok(Vec::new()),
    }
}

/// Where a walk that `at` stands for stood.
fn surroundings(check: &mut Elaborator<'_>, at: Unknown) -> crate::elaboration::Surroundings {
    crate::elaboration::Surroundings {
        standing: crate::elaboration::standing_of(check, at),
        depth: check.writer().unknown_depth(at),
        parts: crate::elaboration::Parts::Kept,
    }
}

/// Whether a part's value at a call is what its candidate is there.
fn holds(
    check: &mut Elaborator<'_>,
    head: usize,
    (path, part): (usize, usize),
    choice: Choice,
) -> Elab<bool> {
    let (Some(value), Some(there)) = (
        check.elaboration.heads[head].paths[path].values[part],
        check.elaboration.heads[head].paths[path].types[part],
    ) else {
        return Ok(false);
    };
    let (node, entry, type_) = {
        let at = &check.elaboration.heads[head];
        (at.node, at.parts[part].entry, at.parts[part].type_)
    };
    // Where the type of its place at the call is not the candidate's, an
    // argument before it differs there: a part, which moves on its own,
    // or one that is no part, where the call does not fit whatever this
    // part is, LUS2001 at the call. The call says nothing of this part,
    // and two values of two types are never compared.
    if !check.converts_with_parts_open(there, type_)? {
        return Ok(true);
    }
    let asked = match choice {
        Choice::Kept => crate::writes::telescoped(check, entry)?,
        Choice::Follows(at) => {
            let (name, _, view) = check.elaboration.heads[head].parts[part].follows[at];
            let current = crate::writes::current(check, name)?;
            let current = check.value(&current)?;
            match view {
                Some(view) => number(check, view, current)?,
                None => current,
            }
        }
        Choice::Fixed | Choice::Opened(_) => return Ok(true),
    };
    crate::tokens::same_part(check, node, type_, value, asked)
}

/// The number of a value through the view of its type.
fn number(check: &mut Elaborator<'_>, view: crate::views::ViewOf, value: Value) -> Elab<Value> {
    let callee = luminus_kernel::Callee::Field(view.view, 0);
    Ok(crate::unify::applied(check, callee, &[value])?.0)
}

/// What the calls wait on solved, once the parts are: they are taken up.
fn opens(check: &mut Elaborator<'_>, head: usize) -> Elab<()> {
    let Some((binder, gate)) = check.elaboration.heads[head].opened else {
        return Ok(());
    };
    let node = check.elaboration.heads[head].node;
    let type_ = check.local_type(binder);
    let there = surroundings(check, gate);
    crate::elaboration::elsewhere(check, there, |check| {
        let typed = check.written_typed(type_)?;
        let fitted = check.fill_unknown(gate, typed)?;
        crate::unify::fitted_at(check, fitted, at_node(node))
    })
}

/// A part solved to what its choice makes it, a function of the binders
/// it is applied to, where the body stands: whether it could be.
fn solve(check: &mut Elaborator<'_>, head: usize, part: usize, choice: Choice) -> Elab<bool> {
    if choice == Choice::Fixed {
        return Ok(true);
    }
    let unknown = check.elaboration.heads[head].parts[part].unknown;
    let Some(value) = value_of(check, head, part, choice)? else {
        return Ok(false);
    };
    let (Some(type_), Some(spine)) = (
        check.entry_type(unknown),
        check.elaboration.heads[head]
            .body
            .as_ref()
            .map(|body| body.spine.clone()),
    ) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let restricts = luminus_kernel::Restricts::Nothing;
    Ok(check
        .solve_to_spine(unknown, type_, &spine, value, restricts)?
        .is_ok())
}

/// What a part is where the body stands, as its choice makes it: none
/// where it cannot be written there.
fn value_of(
    check: &mut Elaborator<'_>,
    head: usize,
    part: usize,
    choice: Choice,
) -> Elab<Option<Value>> {
    let entry = check.elaboration.heads[head].parts[part].entry;
    let Some((rebinding, level, given, opened)) =
        check.elaboration.heads[head].body.as_ref().map(|body| {
            let opened = body.spine.last().copied();
            (body.rebinding.clone(), body.level, body.given, opened)
        })
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let typed = match choice {
        Choice::Kept => match rebinding.written(check, entry, level, given) {
            Ok(typed) => typed,
            // A bound passed refuses where it was met.
            Err(
                stop @ Stop::Refusal(luminus_kernel::Refusal::Wrong(luminus_kernel::Wrong::Bound(
                    _,
                ))),
            ) => {
                return Err(stop);
            }
            Err(Stop::Refusal(_)) => return Ok(None),
            Err(stop) => return Err(stop),
        },
        Choice::Follows(at) => {
            let (_, outside, view) = check.elaboration.heads[head].parts[part].follows[at];
            let binder = rebinding.written(check, outside, level, given)?;
            match view {
                None => binder,
                Some(view) => {
                    let binder = check.value(&binder)?;
                    let number = number(check, view, binder)?;
                    check.written_typed(number)?
                }
            }
        }
        Choice::Opened(field) => {
            let Some(binder) = opened else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            // A value, read where no use is counted: the part stands in
            // types.
            let field = check.field_of(Value::Local(binder), field)?;
            return Ok(Some(field));
        }
        Choice::Fixed => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    Ok(Some(check.value(&typed)?))
}

/// The values of the parts on a path, the fields of the opened binder:
/// at a call, the value of each part that opens there, none where no
/// token answered, and of each other part its value at the entry, which
/// nothing reads and which is of its field's type whatever the call
/// gives; at the entry, where `path` is none, the entry's.
pub(crate) fn opened_values(
    check: &Elaborator<'_>,
    head: usize,
    path: Option<usize>,
) -> Vec<Option<Value>> {
    let at = &check.elaboration.heads[head];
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
