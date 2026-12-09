//! The binders of a loop's join point (`Layout`) and its function type
//! (`signature`): its written variables at their types, what it carries,
//! its invariants and its fuel. Where a value it carries has a type that
//! is a former called on arguments, those arguments are parts its head
//! decides once the body is walked (`luminus_checker_asking`,
//! `heads.rs`): each is an unknown made outside the join point
//! (`part_unknowns`), and the join point has one more erased binder, after
//! its written variables, with a field for each part (`opened_tuple`).
//!
//! Time: O(the binders and the parts of what the loop carries).

use crate::functions::signatures::SourceBinders;
use crate::loops::entry::{Entry, invariant_type};
use crate::loops::handed::handed_type;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use crate::writes::{mark_of, type_of};
use luminus_abstract_syntax::Node;
use luminus_checker_asking::function_drivers::Item;
use luminus_checker_asking::heads::{Handed, Rebinding, WriterLevel, local_of, standing};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::unknown_type;
use luminus_rules::CountReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::{BinderPart, DefaultPart, Typed, Value};

/// The places of a loop's binders (`language/values.md`, `loop`, The
/// translation): its written variables, the binder of its opened parts
/// where something it carries has parts (`luminus_checker_asking`, `heads.rs`), what it carries, its
/// invariants and its fuel.
#[derive(Clone, Copy)]
pub(super) struct Layout {
    pub(super) written: usize,
    pub(super) opened: bool,
    pub(super) carried: usize,
    pub(super) invariants: usize,
    pub(super) fueled: bool,
}

/// What a binder of a loop's join point is.
#[derive(Clone, Copy)]
pub(super) enum Place {
    Written(usize),
    Opened,
    Carried(usize),
    Invariant(usize),
    Fuel,
}

impl Layout {
    /// The binders a call gives before its invariants.
    pub(super) fn given(self) -> usize {
        self.written + usize::from(self.opened) + self.carried
    }

    pub(super) fn fuel_at(self) -> usize {
        self.given() + self.invariants
    }

    pub(super) fn count(self) -> usize {
        self.fuel_at() + usize::from(self.fueled)
    }

    pub(super) fn place(self, position: usize) -> Place {
        let opened = usize::from(self.opened);
        if position < self.written {
            Place::Written(position)
        } else if self.opened && position == self.written {
            Place::Opened
        } else if position < self.given() {
            Place::Carried(position - self.written - opened)
        } else if position < self.fuel_at() {
            Place::Invariant(position - self.given())
        } else {
            Place::Fuel
        }
    }
}

/// A value a loop carries whose type has parts the head decides
/// (`luminus_checker_asking`, `heads.rs`): its place among what is carried, the arguments of its
/// type at the entry, their types, the written variables whose value at
/// the entry each is, and which are parts: every argument that is no
/// type, the address and the part among them (`language/syntax.md`,
/// Where paths meet, where only the former of a token is never opened).
/// One that is a type is not one yet: it stays as the entry wrote it,
/// over the binders, so one the entry wrote over written variables
/// follows them.
struct Parted<'s> {
    index: usize,
    arguments: Vec<Value>,
    types: Vec<Value>,
    follows: Vec<luminus_checker_asking::heads::Follows<'s>>,
    parts: Vec<bool>,
    /// For each argument, the log its former declares there, if any: the
    /// part is then what the turns add to the index at the entry
    /// (`luminus_checker_asking`, `heads.rs`, `Part::log`).
    logs: Vec<Option<luminus_checker_asking::log_entries::Log>>,
}

impl Parted<'_> {
    /// The argument at `position` of the carried type over the binders,
    /// given its part there: the part itself, or at a log the index at
    /// the entry joined with it, since a log only grows.
    fn argument_of(
        &self,
        check: &mut Walking<'_>,
        position: usize,
        part: Value,
    ) -> Stopping<Value> {
        match self.logs[position] {
            Some(log) => luminus_checker_asking::log_entries::joined(
                &mut check.asking(),
                &log,
                self.arguments[position],
                part,
            ),
            None => Ok(part),
        }
    }
}

/// The values a loop carries whose types have parts (`Parted`): each token
/// in a loop that runs whose type at the entry is a former, a constructor
/// or a declared member called on arguments. The value of a
/// cell, and the access that holds it, have none: the value is a written
/// variable of its own (`with_cells`).
fn parted<'s>(
    check: &mut Walking<'s>,
    kind: luminus_rules::terms::Kind,
    written: &[&'s str],
    carried: &[Handed<'s>],
) -> Stopping<Vec<Parted<'s>>> {
    if kind == luminus_rules::terms::Kind::Erased {
        return Ok(Vec::new());
    }
    let mut parted = Vec::new();
    for (index, &handed) in carried.iter().enumerate() {
        if handed.cell
            || index
                .checked_sub(1)
                .is_some_and(|before| carried[before].cell)
        {
            continue;
        }
        // A value used once that is no token is the binder itself at every
        // call, since the body takes it only on a path that leaves: its
        // type never differs there.
        if !handed.token {
            continue;
        }
        let local = standing(&check.checker, handed)?;
        let type_ = check.checker.rules.local_type(local);
        let Some(arguments) = luminus_checker_asking::heads::arguments(&mut check.asking(), type_)?
        else {
            continue;
        };
        let types =
            luminus_checker_asking::heads::argument_types(&mut check.asking(), type_, &arguments)?;
        let declared = luminus_checker_asking::log_entries::logs_of(&mut check.asking(), type_)?;
        let mut follows = Vec::with_capacity(arguments.len());
        let mut parts = Vec::with_capacity(arguments.len());
        let mut logs = Vec::with_capacity(arguments.len());
        for (position, (&argument, &of)) in arguments.iter().zip(&types).enumerate() {
            let log = declared
                .iter()
                .find(|log| log.position == position)
                .copied();
            // What the turns add starts as the unit.
            let start = log.map_or(argument, |log| log.unit());
            follows.push(followed(check, written, start, of)?);
            parts.push(
                check
                    .checker
                    .rules
                    .converting()
                    .settled_head(of)?
                    .sort_parts()
                    .is_none(),
            );
            logs.push(log);
        }
        if parts.iter().any(|&part| part) {
            parted.push(Parted {
                index,
                arguments,
                types,
                follows,
                parts,
                logs,
            });
        }
    }
    Ok(parted)
}

/// The written variables whose value where the walk stands is `value`,
/// of the type `of`, in the order of their bindings: one of that type, or
/// one whose number through the view of its type it is.
// tidy(decides converts_with_parts_open): the written variables a part of a head may follow, its
// candidates
fn followed<'s>(
    check: &mut Walking<'s>,
    written: &[&'s str],
    value: Value,
    of: Value,
) -> Stopping<luminus_checker_asking::heads::Follows<'s>> {
    let mut follows = Vec::new();
    for &name in written {
        let Some((local, _)) = local_of(&check.checker.scope, name) else {
            continue;
        };
        let type_ = type_of(check, name)?;
        if check.asking().converts_with_parts_open(type_, of)? {
            if check
                .asking()
                .converts_with_parts_open(local.into(), value)?
            {
                follows.push((name, local.into(), None));
            }
            continue;
        }
        let Some(view) = luminus_checker_asking::views::view_of(&mut check.asking(), type_)? else {
            continue;
        };
        if !check.asking().converts_with_parts_open(view.system, of)? {
            continue;
        }
        let callee = luminus_rules::Callee::Field(view.view, 0);
        let number =
            luminus_checker_asking::unify::applied(&mut check.asking(), callee, &[local.into()])?.0;
        if check.asking().converts_with_parts_open(number, value)? {
            follows.push((name, local.into(), Some(view)));
        }
    }
    Ok(follows)
}

/// The tuple type of the parts of what a loop carries, each erased, at
/// its type at the entry: the type of its opened binder (`luminus_checker_asking`, `heads.rs`).
fn opened_tuple(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    types: &[Value],
) -> Stopping<Value> {
    let typed = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check
                    .checker
                    .rules
                    .writing()
                    .written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    );
    Ok(check.typing().value(&typed?)?)
}

/// What a loop carries, the values of it with parts, and the unknowns
/// made so far for the parts of each, in order: what a carried type is
/// written from (`carried_type`).
type CarriedParts<'a, 's> = (&'a [Handed<'s>], &'a [Parted<'s>], &'a [Vec<Option<Value>>]);

/// The unknowns of the parts of a value a loop carries (`luminus_checker_asking`, `heads.rs`), made
/// in the scope around the loop, before its binders: each a function of
/// the binders of the join point before the value, the written
/// variables, the opened binder and the values carried before it, each
/// typed as the join point types it (`carried_type`), of the type of its
/// place in the former, so the signature reads it applied to its binders
/// and the body to its own, a Miller pattern either way. A join point's
/// function is typed under its own name, a level past its type: an
/// unknown made among the binders of the type would be read in the body
/// at shifted levels, which nothing can solve another unknown to. The
/// answer is, for each argument, the unknown and its value.
fn part_unknowns<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    before: CarriedParts<'_, 's>,
    (type_, opened): (Value, Value),
    parted: &Parted<'s>,
) -> Stopping<Vec<Option<(luminus_rules::terms::Unknown, Value)>>> {
    let forced = check.checker.rules.converting().force(type_)?;
    let Some(declared) = check.checker.rules.writing().head_type(forced)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let rebinding = Rebinding::of(check.asking().checker, written, true, before.0)?;
    // The binders of the join point before the value.
    let count = written.len() + 1 + parted.index;
    let mut made: Vec<Option<(luminus_rules::terms::Unknown, Value)>> =
        Vec::with_capacity(parted.parts.len());
    for &part in &parted.parts {
        if !part {
            made.push(None);
            continue;
        }
        let depth = check.checker.scope.entries().len();
        let level = WriterLevel::now(&check.asking());
        let typed = luminus_checker_asking::function_drivers::function_type_driven(
            check,
            count,
            Some(luminus_rules::KindStated::Given(
                luminus_rules::terms::Kind::Erased,
            )),
            (None, None),
            |check, position, _| {
                let type_ = match written.get(position) {
                    Some(name) => {
                        let type_ = type_of(check, name)?;
                        rebinding.written(&mut check.checker, type_, level, position)?
                    }
                    None if position == written.len() => {
                        check.checker.rules.writing().written_typed(opened)?
                    }
                    None => {
                        let index = position - written.len() - 1;
                        carried_type(check, before, (&rebinding, level), index, (depth, position))?
                            .0
                    }
                };
                Ok::<_, Stop>(BinderPart {
                    name: None,
                    mark: Some(luminus_rules::terms::Class::Ghost),
                    constant: false,
                    type_,
                })
            },
            |_, _, _, _| Ok(DefaultPart::Written),
            |check, _, local| check.checker.scope.enter(None, local),
            // The type of its place, given the arguments before it as they
            // read over these binders: a part applied to them, any other
            // as the entry wrote it.
            |check, _| {
                let binders: Vec<Value> = check.checker.scope.entries()[depth..]
                    .iter()
                    .map(|entry| Value::from(entry.local))
                    .collect();
                let mut telescope = check.checker.rules.converting().telescope(declared)?;
                for (at, before) in made.iter().enumerate() {
                    let argument = match before {
                        Some((_, part)) => {
                            let callee = luminus_rules::Callee::Value(*part);
                            let applied = luminus_checker_asking::unify::applied(
                                &mut check.asking(),
                                callee,
                                &binders,
                            )?
                            .0;
                            parted.argument_of(check, at, applied)?
                        }
                        None => {
                            let entry = parted.arguments[at];
                            let typed = rebinding.written(
                                &mut check.checker,
                                entry,
                                level,
                                written.len(),
                            )?;
                            check.typing().value(&typed)?
                        }
                    };
                    luminus_checker_asking::unify::give_fitted(
                        &mut check.asking(),
                        &mut telescope,
                        argument,
                    )?;
                }
                let type_ = check.checker.rules.converting().parameter(&telescope)?;
                Ok(check.checker.rules.writing().written_typed(type_)?)
            },
        );
        let expected = check.typing().as_expected(&typed?.0)?;
        let (unknown, hole) = luminus_checker_asking::unify::unknown_at(
            check.checker(),
            expected,
            at_node(node),
            luminus_checker_state::unknowns::Purpose::Made,
        )?;
        let hole = check.typing().value(&hole)?;
        made.push(Some((unknown, hole)));
    }
    Ok(made)
}

/// The type and the mark of the value carried at `index`, the binder at
/// `position` of a telescope of the join point's binders begun at
/// `depth` of the scope: its type around the loop, written over the
/// binders before it, and where it has parts (`parted`, `made`), its
/// former on each part applied to those binders (`luminus_checker_asking`,
/// `heads.rs`, The parts). The one writer of a carried type, which the
/// join point and the unknown of each part read. O(its arguments).
fn carried_type<'s>(
    check: &mut Walking<'s>,
    (carried, parted, made): CarriedParts<'_, 's>,
    (rebinding, level): (&Rebinding, WriterLevel),
    index: usize,
    (depth, position): (usize, usize),
) -> Stopping<(Typed, Option<luminus_rules::terms::Class>)> {
    let (type_, mark) = handed_type(
        &mut lend!(check, Tokens),
        &mut check.cells,
        carried,
        index,
        (depth, position),
    )?;
    let mut type_ = rebinding.written(&mut check.checker, type_, level, position)?;
    let Some(at) = parted.iter().position(|one| one.index == index) else {
        return Ok((type_, mark));
    };
    let binders: Vec<Value> = check.checker.scope.entries()[depth..depth + position]
        .iter()
        .map(|entry| Value::from(entry.local))
        .collect();
    let value = check.typing().value(&type_)?;
    let mut arguments = luminus_checker_asking::heads::arguments(&mut check.asking(), value)?
        .ok_or(luminus_rules::Wrong::malformed())?;
    let parts = made.get(at).ok_or(luminus_rules::Wrong::malformed())?;
    for (place, (argument, part)) in arguments.iter_mut().zip(parts).enumerate() {
        if let Some(part) = part {
            let callee = luminus_rules::Callee::Value(*part);
            let applied =
                luminus_checker_asking::unify::applied(&mut check.asking(), callee, &binders)?.0;
            *argument = parted[at].argument_of(check, place, applied)?;
        }
    }
    let with = check
        .typing()
        .with_arguments(value, &arguments)?
        .ok_or(luminus_rules::Wrong::malformed())?;
    type_ = check.checker.rules.writing().written_typed(with)?;
    Ok((type_, mark))
}

/// The function type of a loop's join point (`Layout`): its written
/// variables at their types, the binder of its opened parts, whose type is
/// an unknown, what it carries, each value with parts at its former on
/// an unknown for each, its invariants as the entry read them, to its
/// result. Where the type of its value names what was bound before the
/// loop (`writes.rs`, `Reading`), the result names those locals and not
/// the binders that stand for them. The answer is the type, and the parts
/// with the opened binder where it has them.
#[allow(clippy::type_complexity)]
pub(super) fn signature<'s>(
    check: &mut Walking<'s>,
    (kind, node): (luminus_rules::terms::Kind, Node),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    (result, meeting, reading): (Value, Option<usize>, crate::writes::Reading),
    mut fuel: Option<&mut Option<luminus_checker_tokens::call::fuel::Made>>,
) -> Stopping<(
    Typed,
    Option<(luminus_rules::Local, luminus_rules::terms::Unknown)>,
    Vec<luminus_checker_asking::heads::Part<'s>>,
)> {
    let parted = parted(check, kind, written, carried)?;
    let layout = Layout {
        written: written.len(),
        opened: !parted.is_empty(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled: fuel.is_some(),
    };
    let mut types: Vec<(Value, Option<luminus_rules::terms::Class>)> =
        Vec::with_capacity(written.len());
    for name in written {
        types.push((type_of(check, name)?, mark_of(&check.checker.scope, name)));
    }
    let rebinding = Rebinding::of(check.asking().checker, written, layout.opened, carried)?;
    let depth = check.checker.scope.entries().len();
    let level = WriterLevel::now(&check.asking());
    let mut marks = Vec::with_capacity(carried.len());
    for index in 0..carried.len() {
        marks.push(
            handed_type(
                &mut lend!(check, Tokens),
                &mut check.cells,
                carried,
                index,
                (depth, layout.given()),
            )?
            .1,
        );
    }
    let source = SourceBinders::new(check, invariants);
    let opened = std::cell::Cell::new(None);
    // The opened binder holds a field for every part, at its type at the
    // entry; the parts of each value carried are made in the scope around
    // the loop, and so is what its calls wait on.
    let opened_type = match layout.opened {
        true => {
            let types: Vec<Value> = parted
                .iter()
                .flat_map(|one| {
                    one.types
                        .iter()
                        .zip(&one.parts)
                        .filter(|(_, part)| **part)
                        .map(|(type_, _)| *type_)
                })
                .collect();
            Some(opened_tuple(&mut check.asking(), &types)?)
        }
        false => None,
    };
    let gate = match layout.opened {
        true => {
            let typed = unknown_type(check.checker(), at_node(node))?;
            let value = check.typing().value(&typed)?;
            check.checker.rules.converting().waits_on(value)?
        }
        false => None,
    };
    let mut parts: Vec<luminus_checker_asking::heads::Part<'s>> = Vec::new();
    let mut made: Vec<Vec<Option<Value>>> = Vec::with_capacity(parted.len());
    for one in &parted {
        let Some(opened_type) = opened_type else {
            break;
        };
        let local = standing(&check.checker, carried[one.index])?;
        let type_ = check.checker.rules.local_type(local);
        let unknowns = part_unknowns(
            check,
            node,
            written,
            (carried, &parted, &made),
            (type_, opened_type),
            one,
        )?;
        let mut values = Vec::with_capacity(unknowns.len());
        for (argument, made) in unknowns.into_iter().enumerate() {
            let Some((unknown, value)) = made else {
                values.push(None);
                continue;
            };
            let log = one.logs[argument].map(|log| (log, one.arguments[argument]));
            parts.push(luminus_checker_asking::heads::Part {
                carried: one.index,
                argument: argument as u32,
                unknown,
                type_: one.types[argument],
                entry: log.map_or(one.arguments[argument], |(log, _)| log.unit()),
                follows: one.follows[argument].clone(),
                log,
            });
            values.push(Some(value));
        }
        made.push(values);
    }
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        layout.count(),
        Some(luminus_rules::KindStated::Given(kind)),
        (None, None),
        |check, position, _| match layout.place(position) {
            Place::Written(at) => {
                let (type_, mark) = types[at];
                let type_ = rebinding.written(&mut check.checker, type_, level, position)?;
                // A constant the loop writes is a binder of its join
                // point, which the rules refuse as written on a path it
                // does not decide (LUS2034).
                let name = written[at];
                let constant = matches!(local_of(&check.checker.scope, name), Some((local, _)) if check.checker.rules.is_constant(local));
                Ok::<_, Stop>(BinderPart {
                    name: Some(check.checker.rules.name(name)),
                    mark,
                    constant,
                    type_,
                })
            }
            // Erased, of a type the head solves once the body is walked.
            Place::Opened => Ok(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check
                    .checker
                    .rules
                    .writing()
                    .written_typed(opened_type.ok_or(luminus_rules::Wrong::malformed())?)?,
            }),
            Place::Carried(index) => {
                let (type_, mark) = carried_type(
                    check,
                    (carried, &parted, &made),
                    (&rebinding, level),
                    index,
                    (depth, position),
                )?;
                let name = carried[index]
                    .name
                    .map(|name| check.checker.rules.name(name));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            // An invariant is of the type the entry read, given the
            // binders.
            Place::Invariant(at) => {
                let Some(entry) = entry else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                let read = (written.len(), depth);
                let type_ = invariant_type(
                    &mut check.asking(),
                    entry.shape,
                    read,
                    (depth + layout.given(), at),
                )?;
                Ok(BinderPart {
                    name: source.name(check, at),
                    mark: source.mark(check, at),
                    constant: false,
                    type_: rebinding.written(&mut check.checker, type_, level, position)?,
                })
            }
            Place::Fuel => {
                let binders: Vec<(Option<&str>, luminus_rules::Local)> =
                    check.checker.scope.entries()[depth..]
                        .iter()
                        .map(|entry| (entry.name, entry.local))
                        .collect();
                let (type_, made) =
                    crate::termination::fuel::binder(check, node, &binders, written.len())?;
                if let Some(slot) = fuel.as_deref_mut() {
                    *slot = Some(made);
                }
                Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_,
                })
            }
        },
        |check, position, _, asked| match layout.place(position) {
            // The value of a cell is found where the access to it is.
            Place::Carried(index) if carried[index].cell => Ok(DefaultPart::Found),
            Place::Written(_) | Place::Opened | Place::Carried(_) => Ok(DefaultPart::Written),
            // The fuel is found, as `= _` is: a call leaves it out
            // (`measure.rs`, `at_call`).
            Place::Fuel => Ok(DefaultPart::Found),
            // An invariant left out is found, as a binder with `= _` is.
            Place::Invariant(at) => Ok(match source.default(check, at, asked)? {
                DefaultPart::Written => DefaultPart::Found,
                other @ (DefaultPart::Found | DefaultPart::Given(_)) => other,
            }),
        },
        |check, position, local| match layout.place(position) {
            Place::Written(at) => {
                let mark = types[at].1;
                check
                    .checker
                    .scope
                    .enter_marked(Some(written[at]), local, mark);
            }
            Place::Opened => {
                opened.set(Some(local));
                check
                    .checker
                    .scope
                    .enter_own(local, Some(luminus_rules::terms::Class::Ghost));
            }
            Place::Carried(index) => {
                check
                    .checker
                    .scope
                    .enter_marked(carried[index].name, local, marks[index]);
            }
            Place::Fuel => check.checker.scope.enter_own(local, None),
            Place::Invariant(at) => source.bound(check, at, local),
        },
        |check, _| {
            let rebinding = match reading.names_the_written() {
                true => rebinding.clone(),
                false => rebinding.leaving_the_first(written.len()),
            };
            match meeting {
                // The result is an unknown under the binders, which the
                // meeting solves to what it decides, read over them.
                Some(meeting) => {
                    let typed = luminus_checker_tokens::call::checked::unknown_type(
                        check.checker(),
                        at_node(node),
                    )?;
                    let value = check.typing().value(&typed)?;
                    let inner = check
                        .checker
                        .rules
                        .converting()
                        .waits_on(value)?
                        .ok_or(luminus_rules::Wrong::malformed())?;
                    crate::meetings::decision::read_under(
                        &mut check.meetings,
                        meeting,
                        (inner, rebinding),
                        (level, layout.given()),
                    );
                    Ok(typed)
                }
                None => rebinding.written(&mut check.checker, result, level, layout.given()),
            }
        },
    );
    let typed = typed?.0;
    let opened = match (opened.get(), gate) {
        (Some(binder), Some(gate)) => Some((binder, gate)),
        _ => None,
    };
    Ok((typed, opened, parts))
}
