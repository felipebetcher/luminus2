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
//! A part it reads is kept there (`needed`), the strongest candidate, and
//! the decision leaves it so: a call that gives it another value does not
//! fit its join point, LUS2001 at the call.
//!
//! Time: for each round, O(the calls times the parts) comparisons, each
//! a conversion or a decided goal; at most the parts times (the written
//! variables + 2) rounds. Space: for each call, a value for each part.

use luminus_kernel::Value;
use luminus_syntax::Node;
use luminus_terms::Read as _;
use luminus_terms::Unknown;

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::loops::{Handed, Rebinding, WriterLevel};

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
}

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
    /// The token that answers each value carried with parts, by its place.
    answers: Vec<(usize, crate::tokens::Held)>,
    values: Vec<Option<Value>>,
}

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

/// A call of the loop, a path of its head: which token answers each
/// value carried that has parts, and the value of each part there. The
/// answer is the path's place; where the call stands is told once it
/// waits (`stands`).
pub(crate) fn path(check: &mut Elaborator<'_>, head: usize) -> Elab<usize> {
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
    let parts: Vec<(usize, u32)> = check.elaboration.heads[head]
        .parts
        .iter()
        .map(|part| (part.carried, part.argument))
        .collect();
    let mut values = Vec::with_capacity(parts.len());
    for (carried, argument) in parts {
        let held = answers
            .iter()
            .find(|(index, _)| *index == carried)
            .and_then(|(_, held)| held.as_ref());
        values.push(match held {
            Some(held) => {
                crate::meetings::part_at(check, held.type_, &[argument])?.map(|(value, _)| value)
            }
            None => None,
        });
    }
    let paths = &mut check.elaboration.heads[head].paths;
    let answers = answers
        .into_iter()
        .filter_map(|(index, held)| held.map(|held| (index, held)))
        .collect();
    paths.push(Path {
        at: None,
        answers,
        values,
    });
    Ok(paths.len() - 1)
}

/// The token that answered each value carried with parts on a path, by
/// the value's place: the call gives it, cast where its type is proved
/// the binder's (`expression::checked`).
pub(crate) fn answers(
    check: &Elaborator<'_>,
    head: usize,
    path: usize,
) -> Vec<(usize, crate::tokens::Held)> {
    check.elaboration.heads[head].paths[path].answers.clone()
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

/// A step that cannot wait, as a read of a cell that takes its equation
/// apart where it stands, reads the parts in `value` of a head that waits:
/// each is kept, its value at the entry, and the decision leaves it so. A
/// call that gives it another value is refused when it is made, as any
/// call that does not fit its join point. A part kept so where it cannot
/// be written in the body is left for the step to say.
pub(crate) fn needed(check: &mut Elaborator<'_>, value: Value) -> Elab<()> {
    if !check
        .elaboration
        .heads
        .iter()
        .any(|head| head.opened.is_some() && head.decided.is_none())
    {
        return Ok(());
    }
    for unknown in check.unknowns_held(value)? {
        keeps(check, unknown)?;
    }
    Ok(())
}

/// A step that cannot wait met `unknown` (`needed`): where it is a part of
/// a head that waits, it is kept, and the answer is whether it was.
pub(crate) fn keeps(check: &mut Elaborator<'_>, unknown: Unknown) -> Elab<bool> {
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

/// What a content is where a step reads it (`Check::content_value`):
/// `.Uninitialized` as none, `.Initialized(v)` as `v`, nothing where it is
/// no constructor. A step reads it where it stands and cannot wait, so a
/// part of a head that waits it meets is kept (`keeps`). The one reader of
/// a content in the elaborator (`luminus_cli/tests/structure.rs`).
pub(crate) fn content_value(
    check: &mut Elaborator<'_>,
    content: Value,
) -> Elab<Option<Option<Value>>> {
    loop {
        let read = check.content_value(content)?;
        if read.is_some() {
            return Ok(read);
        }
        match check.waits_on(content)? {
            Some(unknown) if keeps(check, unknown)? => {}
            _ => return Ok(read),
        }
    }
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
    let Some(value) = check.elaboration.heads[head].paths[path].values[part] else {
        return Ok(false);
    };
    let (node, entry, type_) = {
        let at = &check.elaboration.heads[head];
        (at.node, at.parts[part].entry, at.parts[part].type_)
    };
    let asked = match choice {
        Choice::Kept => crate::loops::telescoped(check, entry)?,
        Choice::Follows(at) => {
            let (name, _, view) = check.elaboration.heads[head].parts[part].follows[at];
            let current = crate::loops::current(check, name)?;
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
    Ok(check.solve_to_spine(unknown, type_, &spine, value)?.is_ok())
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
/// at a call, its values, none where no token answered; at the entry,
/// where `path` is none, the entry's.
pub(crate) fn opened_values(
    check: &Elaborator<'_>,
    head: usize,
    path: Option<usize>,
) -> Vec<Option<Value>> {
    let at = &check.elaboration.heads[head];
    (0..at.parts.len())
        .map(|part| match path {
            Some(path) => at.paths[path].values[part],
            None => Some(at.parts[part].entry),
        })
        .collect()
}
