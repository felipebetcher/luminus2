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
//! Time: for each round, O(the calls times the parts) comparisons, each
//! a conversion or a decided goal; at most the parts times (the written
//! variables + 2) rounds. Space: for each call, a value for each part.

use luminus_kernel::{Fresh, Typed, Value};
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
    /// The binder of the opened parts, and its type, an unknown.
    opened: Option<(luminus_kernel::Local, Unknown)>,
    parts: Vec<Part<'s>>,
    paths: Vec<Path>,
    /// For each part, where the decision left it; none before it.
    decided: Option<Vec<Choice>>,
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
    /// How the scope around reads as the telescope, where the part's
    /// binder stands: the first `open` binders, the first at `level`.
    pub(crate) rebinding: Rebinding,
    pub(crate) level: WriterLevel,
    pub(crate) open: usize,
}

/// A call of the loop: where it stood, by the unknown that stands for
/// it, and the value of each part there, none where no token answers.
struct Path {
    at: Option<Unknown>,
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
        }
    }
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
        if let Some(h) = &held {
            eprintln!(
                "ZZ path answer {}: {}",
                h.path.len(),
                crate::printer::printed(check, h.type_)
            );
        }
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
    paths.push(Path { at: None, values });
    Ok(paths.len() - 1)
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
        eprintln!("ZZ round {:?} failing {:?}", choices, failing);
        if failing.is_empty() {
            break;
        }
        for part in failing {
            choices[part] = next(check, head, part, choices[part]);
        }
    }
    // The opened parts are the fields of the opened binder, in order.
    let mut field = 0;
    for choice in &mut choices {
        if let Choice::Opened(_) = choice {
            *choice = Choice::Opened(field);
            field += 1;
        }
    }
    eprintln!(
        "ZZ decided {:?} paths={}",
        choices,
        check.elaboration.heads[head].paths.len()
    );
    for path in &check.elaboration.heads[head].paths {
        eprintln!(
            "ZZ path at={:?} values={}",
            path.at.is_some(),
            path.values.len()
        );
    }
    solve_opened(check, head, &choices)?;
    for part in 0..count {
        solve(check, head, part, choices[part])?;
    }
    check.elaboration.heads[head].decided = Some(choices);
    crate::unify::drain(check)?;
    Ok(())
}

/// The candidate after `choice` for a part.
fn next(check: &Elaborator<'_>, head: usize, part: usize, choice: Choice) -> Choice {
    let follows = check.elaboration.heads[head].parts[part].follows.len();
    match choice {
        Choice::Kept if follows > 0 => Choice::Follows(0),
        Choice::Follows(at) if at + 1 < follows => Choice::Follows(at + 1),
        _ => Choice::Opened(0),
    }
}

/// The parts that fail at some call with every part solved to its
/// candidate, in an attempt given up.
fn failing(check: &mut Elaborator<'_>, head: usize, choices: &[Choice]) -> Elab<Vec<usize>> {
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        for (part, &choice) in choices.iter().enumerate() {
            if matches!(choice, Choice::Kept | Choice::Follows(_)) {
                solve(check, head, part, choice)?;
            }
        }
        let mut failing = Vec::new();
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
    let forced = check.force(value)?;
    let app = check.application(forced)?;
    if let Some((_, args)) = app {
        for a in args {
            let w = check.waits_on(a)?;
            eprintln!(
                "ZZ arg waits on {:?}; parts {:?}",
                w,
                check.elaboration.heads[head]
                    .parts
                    .iter()
                    .map(|p| p.unknown)
                    .collect::<Vec<_>>()
            );
        }
    }
    let same = crate::tokens::same_part(check, node, type_, value, asked)?;
    eprintln!(
        "ZZ holds {:?}: {} vs {} = {}",
        choice,
        crate::printer::printed(check, value),
        crate::printer::printed(check, asked),
        same
    );
    Ok(same)
}

/// The number of a value through the view of its type.
fn number(check: &mut Elaborator<'_>, view: crate::views::ViewOf, value: Value) -> Elab<Value> {
    let callee = luminus_kernel::Callee::Field(view.view, 0);
    Ok(crate::unify::applied(check, callee, &[value])?.0)
}

/// The type of the opened binder solved to the tuple of the opened
/// parts' types.
fn solve_opened(check: &mut Elaborator<'_>, head: usize, choices: &[Choice]) -> Elab<()> {
    let Some((_, unknown)) = check.elaboration.heads[head].opened else {
        return Ok(());
    };
    let types: Vec<Value> = choices
        .iter()
        .enumerate()
        .filter(|(_, choice)| matches!(choice, Choice::Opened(_)))
        .map(|(part, _)| check.elaboration.heads[head].parts[part].type_)
        .collect();
    let node = check.elaboration.heads[head].node;
    let there = surroundings(check, unknown);
    crate::elaboration::elsewhere(check, there, |check| {
        let depth = check.elaboration.scope.len();
        let typed = crate::signatures::tuple_type_driven(
            check,
            types.len(),
            |check, position, _| {
                Ok(luminus_kernel::BinderPart {
                    name: None,
                    mark: Some(luminus_terms::Class::Ghost),
                    constant: false,
                    type_: check.written_typed(types[position])?,
                })
            },
            |_, _, _, _| Ok(luminus_kernel::DefaultPart::Written),
            |check, _, local| check.elaboration.enter(None, local),
        );
        check.elaboration.leave(depth);
        let fitted = check.fill_unknown(unknown, typed?)?;
        crate::unify::fitted_at(check, fitted, at_node(node))
    })
}

/// A part solved to what its choice makes it, in its scope.
fn solve(check: &mut Elaborator<'_>, head: usize, part: usize, choice: Choice) -> Elab<()> {
    let (unknown, node, opened) = {
        let at = &check.elaboration.heads[head];
        (at.parts[part].unknown, at.node, at.opened)
    };
    if choice == Choice::Fixed {
        return Ok(());
    }
    let there = surroundings(check, unknown);
    crate::elaboration::elsewhere(check, there, |check| {
        let typed = value_of(check, head, part, (choice, opened))?;
        let v = check.value(&typed)?;
        eprintln!(
            "ZZ solve {part} {:?} to {}",
            choice,
            crate::printer::printed(check, v)
        );
        let fitted = check.fill_unknown(unknown, typed)?;
        let r = crate::unify::fitted_at(check, fitted, at_node(node));
        eprintln!(
            "ZZ solved {part}: {} ok={}",
            check.writer().solution(unknown).is_some(),
            r.is_ok()
        );
        r
    })
}

/// What a part is where its binder stands, as its choice makes it.
fn value_of(
    check: &mut Elaborator<'_>,
    head: usize,
    part: usize,
    (choice, opened): (Choice, Option<(luminus_kernel::Local, Unknown)>),
) -> Elab<Typed> {
    let (entry, rebinding, level, open) = {
        let at = &check.elaboration.heads[head].parts[part];
        (at.entry, at.rebinding.clone(), at.level, at.open)
    };
    match choice {
        Choice::Kept => rebinding.written(check, entry, level, open),
        Choice::Follows(at) => {
            let (_, outside, view) = check.elaboration.heads[head].parts[part].follows[at];
            let binder = rebinding.written(check, outside, level, open)?;
            match view {
                None => Ok(binder),
                Some(view) => {
                    let binder = check.value(&binder)?;
                    let number = number(check, view, binder)?;
                    Ok(check.written_typed(number)?)
                }
            }
        }
        Choice::Opened(field) => {
            let Some((binder, _)) = opened else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let subject = check.subject();
            let whole = check.variable(Fresh::NEW, binder)?;
            Ok(check.projection(Fresh::NEW, whole, &subject, field)?)
        }
        Choice::Fixed => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The values of the opened parts on a path: at a call, its values; at
/// the entry, none, and the entry's values are read.
pub(crate) fn opened_values(
    check: &Elaborator<'_>,
    head: usize,
    path: Option<usize>,
) -> Vec<Option<Value>> {
    let at = &check.elaboration.heads[head];
    let Some(choices) = &at.decided else {
        return Vec::new();
    };
    choices
        .iter()
        .enumerate()
        .filter(|(_, choice)| matches!(choice, Choice::Opened(_)))
        .map(|(part, _)| match path {
            Some(path) => at.paths[path].values[part],
            None => Some(at.parts[part].entry),
        })
        .collect()
}
