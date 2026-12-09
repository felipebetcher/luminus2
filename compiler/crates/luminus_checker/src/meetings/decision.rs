//! The meeting decided once every end is walked (`decide`): first an
//! unknown a path made and left in a token it gives back, pressed where
//! the paths meet, so a part of a loop begun before that it waits on is
//! kept at its value at the entry (`language/values.md`, The carried
//! type) before the result is written under a join point's binders;
//! then which tokens cross, the parts that are opened, shared or read back, or that are
//! the token another crossing leaves (`token_named`), the result
//! solved, the value alone where nothing crosses and nothing is written,
//! else the tuple of the written names, the value, the opened parts,
//! erased, and the tokens (`result_type`); and what each end gives once
//! it is (`give`).
//!
//! Time: O(the types of the tokens the ends give) to find what a path
//! left, O(the opened parts squared times the ends) to share them, and
//! O(the crossings) for what each end gives.

use crate::meetings::crossing::{inside, made_inside};
use crate::meetings::meeting::{
    Change, Decided, End, EndValue, Given, Inner, Opened, Opening, Reached,
};
use crate::meetings::opened::{opened_at, opened_type, openings, written_open};
use crate::meetings::read_back::read_back;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::heads::{arguments, differing, where_it_stands};
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node, waits};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::waited::{Reader, Unwritten, Waited};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_checker_tokens::waits::stages::{Boundary, pressed};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::terms::Unknown;
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Typed, Value};

/// Which ends of a meeting are walked where it is decided.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum EndsWalked {
    /// Every end: the part whose ends meet is walked.
    Every,
    /// Those walked so far: a rule read the result before the rest
    /// (`decided_early.rs`), and an end walked after may be reached.
    SoFar,
}

/// Decides the meeting over the ends `walked` says: which tokens cross,
/// the parts that are one, and the result, which each end then gives. The
/// answer says whether the result is a tuple, to open in front.
// tidy(decides converts_with_parts_open): the opened parts of a meeting that are one field
// tidy(forces_wait paths_meet): what a path of the meeting left unfixed in a token it gives back
pub(crate) fn decide(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    walked: EndsWalked,
) -> Stopping<bool> {
    if let Some(decided) = check.meetings[meeting].decided.as_ref() {
        return Ok(decided.tuple);
    }
    let (count, ends) = {
        let meeting = &check.meetings[meeting];
        (
            meeting.crossing.as_ref().map_or(0, Vec::len),
            meeting.ends.len(),
        )
    };
    // What a path left unfixed in a token it gives back is pressed where
    // the paths meet, before anything reads the result: a part of a loop
    // begun before the meeting that it waits on is kept, its value at the
    // entry (`language/values.md`, The carried type), and the result
    // written under the binders of a join point reads it fixed.
    let since = check.meetings[meeting].heads_before;
    let at = Boundary::paths_meet().heads_since(since);
    pressed(check, at, |check| {
        where_it_stands(check, |check| left_in_a_path(check, meeting))
    })?;
    // What opens is read again now that every end is walked, the ends in
    // the order walked: a part that names a local of the meeting, then
    // each part an end's answer differs at. What the walk opened so far
    // served its requests only: a part of a loop's head that an end held
    // named the body's binders then, and is decided only once the body
    // is (`luminus_checker_asking`, `heads.rs`).
    let depth = check.meetings[meeting].depth;
    for at in 0..count {
        let type_ = check.meetings[meeting].crossing.as_ref().unwrap()[at].type_;
        let mut opened = Vec::new();
        if let Some(arguments) = arguments(&mut check.asking(), type_)? {
            for (position, argument) in arguments.into_iter().enumerate() {
                inside(check, argument, depth, vec![position as u32], &mut opened)?;
            }
        }
        for end in 0..ends {
            let Some(answer) = check.meetings[meeting].ends[end]
                .answers()
                .map(|answers| answers[at].type_)
            else {
                continue;
            };
            let differ = differing(&mut check.asking(), type_, &opened, answer)?;
            opened.extend(differ);
        }
        // A part inside a part opened is opened with it.
        let whole = opened.clone();
        opened.retain(|path| {
            !whole
                .iter()
                .any(|other| other.len() < path.len() && path.starts_with(other))
        });
        if check.meetings[meeting].crossing.is_some() {
            check.meetings.change(meeting, |meeting| {
                let crossing = &mut meeting.crossing.as_mut().unwrap()[at];
                let before = std::mem::replace(&mut crossing.opened, opened);
                ((), Change::Opened { at, before })
            });
        }
    }
    // An outside token every end left as it was does not cross.
    let mut crosses = Vec::with_capacity(count);
    for at in 0..count {
        let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
        let stays = crossing.outside.as_ref().is_some_and(|(local, path)| {
            check.meetings[meeting]
                .ends
                .iter()
                .filter_map(End::answers)
                .all(|answers| answers[at].local == *local && answers[at].path == *path)
        });
        if !stays {
            crosses.push(at);
        }
    }
    // A part that is, at every end, the token that leaves there for a
    // crossing before it is that token as it leaves, and is not opened.
    // Opened parts that hold one value at every end are one.
    let mut tokens = Vec::new();
    let mut shared: Vec<Opened> = Vec::new();
    for (place, &at) in crosses.iter().enumerate() {
        let opened = openings(check, meeting, at)?;
        for path in opened {
            if let Some(named) = token_named(check, meeting, &crosses[..place], (at, &path))? {
                tokens.push((at, path, named));
                continue;
            }
            let mut joined = None;
            'groups: for (group, members) in shared.iter().enumerate() {
                let (other, other_path) = members[0].clone();
                for end in 0..ends {
                    if check.meetings[meeting].ends[end].answers().is_none() {
                        continue;
                    }
                    let mine = opened_at(check, meeting, end, (at, &path))?;
                    let theirs = opened_at(check, meeting, end, (other, &other_path))?;
                    if !check.asking().converts_with_parts_open(mine, theirs)? {
                        continue 'groups;
                    }
                }
                joined = Some(group);
                break;
            }
            match joined {
                Some(group) => shared[group].push((at, path)),
                None => shared.push(vec![(at, path)]),
            }
        }
    }
    // A part a `match` on a variable leaves different is the `match` of
    // the variable over what each end leaves.
    let mut read = Vec::new();
    let mut erased = Vec::with_capacity(shared.len());
    for members in shared {
        match read_back(check, (node, meeting), &members[0])? {
            Some(value) => read.push((members, value)),
            None => erased.push(members),
        }
    }
    let shared = erased;
    // A meeting no end of which a value reaches is reached by no value:
    // what follows it holds the `Empty` its ends give, where that is new,
    // an end refuted by the contradiction, and its start was not known so
    // already. An end the rules read as ended says so itself. Decided
    // before every end is walked, it is not known so: an end after may be
    // reached (`language/tokens.md`, Where the hypotheses contradict: "a
    // meeting no path of which a value reaches").
    let ended = &check.meetings[meeting].ends;
    let unreached = walked == EndsWalked::Every
        && !check.meetings[meeting].begun_unreached
        && ended.iter().any(|end| matches!(end, End::Refuted))
        && ended.iter().all(|end| end.answers().is_none());
    let tuple = !crosses.is_empty()
        || unreached
        || !check.meetings[meeting].written.is_empty()
        || !check.meetings[meeting].handed.is_empty();
    let decided = Decided {
        crosses,
        shared,
        read,
        tuple,
        unreached,
        tokens,
    };
    check.meetings.change(meeting, |at| {
        ((), Change::Decided(at.decided.replace(decided)))
    });
    let result = check.meetings[meeting].result;
    let decided = match tuple {
        true => {
            let typed = result_type(check, meeting)?;
            check.typing().value(&typed)?
        }
        false => check.meetings[meeting].value.type_(),
    };
    // The result of each join point is that type read under its binders.
    let inner = check.meetings.change(meeting, |at| {
        let inner = std::mem::take(&mut at.inner);
        (inner.clone(), Change::Inner(inner))
    });
    for one in inner {
        luminus_checker_state::checker::where_entry_stands(
            check,
            (one.unknown, luminus_checker_state::checker::Parts::Kept),
            |check| {
                let typed =
                    one.rebinding
                        .written(&mut check.checker, decided, one.level, one.open)?;
                let fitted = check
                    .checker
                    .rules
                    .writing()
                    .fill_unknown(one.unknown, typed)?;
                luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at_node(node))
            },
        )??;
    }
    // The result is that type, not one it fits: it is solved to it.
    match check.checker.rules.converting().waits_on(result.type_())? {
        Some(unknown) => match check
            .checker
            .rules
            .writing()
            .solve_to(unknown, decided, None)?
            .read_again_by(&mut check.checker, Reader::Comparison)
        {
            Ok(Some(())) => {}
            // Where the solution cannot be written, the two are compared,
            // which waits where it must.
            Ok(None) | Err(Unwritten::OutOfScope | Unwritten::Occurs | Unwritten::OtherType) => {
                luminus_checker_asking::woken::fits(
                    &mut check.asking(),
                    decided,
                    result.type_(),
                    at_node(node),
                )?;
            }
            Err(Unwritten::Wrong(wrong)) => return Err(wrong.into()),
        },
        None => luminus_checker_asking::woken::fits(
            &mut check.asking(),
            decided,
            result.type_(),
            at_node(node),
        )?,
    }
    crate::walk::steps::drain(check)?;
    Ok(tuple)
}

/// What the ends of a meeting leave, read where the paths meet: an
/// unknown a path made that the type of a token it leaves still holds is
/// waited on, so the reading presses it there (`decide`).
fn left_in_a_path(check: &mut Walking<'_>, meeting: usize) -> Stopping<()> {
    let depth = check.meetings[meeting].depth;
    for end in 0..check.meetings[meeting].ends.len() {
        let types: Vec<Value> = check.meetings[meeting].ends[end]
            .answers()
            .map(|answers| answers.iter().map(|held| held.type_).collect())
            .unwrap_or_default();
        for type_ in types {
            if let Some(unknown) = made_inside(&mut check.checker, type_, depth)? {
                return Err(waits(unknown));
            }
        }
    }
    Ok(())
}

/// The place among `before`, the crossings that come before a part's own,
/// of the one whose token is that part at every end a value reaches,
/// where there is one: the part is then that token as it leaves
/// (`language/syntax.md`, Where paths meet, Parts that differ). The part
/// is of the token's type, and its value at each end is the token's. None
/// where no end is reached. O(`before` times the ends).
// tidy(decides converts_with_parts_open): a part of a token's type that is the token another leaves
fn token_named(
    check: &mut Walking<'_>,
    meeting: usize,
    before: &[usize],
    (at, part): (usize, &Opening),
) -> Stopping<Option<usize>> {
    if !matches!(part, Opening::Argument(_)) {
        return Ok(None);
    }
    let Some(type_) = opened_type(check, meeting, (at, part))? else {
        return Ok(None);
    };
    let ends = check.meetings[meeting].ends.len();
    'tokens: for (place, &other) in before.iter().enumerate() {
        let mut reached = false;
        for end in 0..ends {
            let Some(held) = check.meetings[meeting].ends[end]
                .answers()
                .map(|answers| answers[other].clone())
            else {
                continue;
            };
            if !check.asking().converts_with_parts_open(type_, held.type_)? {
                continue 'tokens;
            }
            let value = opened_at(check, meeting, end, (at, part))?;
            let token =
                luminus_checker_tokens::moves::mend::held_value(&mut check.asking(), &held)?;
            if !check.asking().converts_with_parts_open(value, token)? {
                continue 'tokens;
            }
            reached = true;
        }
        if reached {
            return Ok(Some(place));
        }
    }
    Ok(None)
}

/// The tuple type of the result: the written names at their types, the
/// value, read over them as the meeting's reading says (`writes.rs`,
/// `Reading`), the opened parts, erased, then the tokens that cross at their
/// types over those parts, a part that is the token before it written
/// as that token's field.
fn result_type(check: &mut Walking<'_>, meeting: usize) -> Stopping<Typed> {
    let (written, handed, value, reading, shared, crosses, read, unreached, tokens) = {
        let meeting = &check.meetings[meeting];
        let decided = meeting.decided.as_ref().unwrap();
        (
            meeting.written.clone(),
            meeting.handed.clone(),
            meeting.value.type_(),
            meeting.reading,
            decided.shared.clone(),
            decided.crosses.clone(),
            decided.read.clone(),
            decided.unreached,
            decided.tokens.clone(),
        )
    };
    let mut fields: Vec<(Option<&str>, Value, Option<luminus_rules::terms::Class>)> = Vec::new();
    for name in &written {
        fields.push((
            Some(*name),
            crate::writes::type_of(check, name)?,
            crate::writes::mark_of(&check.checker.scope, name),
        ));
    }
    fields.push((Some("value"), value, None));
    for &one in &handed {
        let local = luminus_checker_asking::heads::standing(&check.checker, one)?;
        let mark = check.checker.scope.mark_of_local(local);
        fields.push((one.name, check.checker.rules.local_type(local), mark));
    }
    for members in &shared {
        let (at, part) = &members[0];
        let Some(type_) = opened_type(check, meeting, (*at, part))? else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        fields.push((None, type_, Some(luminus_rules::terms::Class::Ghost)));
    }
    if unreached {
        let node = check.meetings[meeting].node;
        let empty = check.checker.needed(
            luminus_names::role_table::Role::Empty,
            luminus_checker_state::checker::node(node),
            "a meeting no value reaches",
        )?;
        let empty = luminus_checker_asking::library::applied(&mut check.asking(), empty, &[])?;
        fields.push((None, empty, Some(luminus_rules::terms::Class::Ghost)));
    }
    let first = fields.len();
    let depth = check.checker.scope.entries().len();
    // The fields are named by their levels in the writer
    // (`writes::WriterLevel`).
    let level = luminus_checker_asking::heads::WriterLevel::now(&check.asking());
    let rebinding = luminus_checker_asking::heads::Rebinding::of(
        check.asking().checker,
        &written,
        true,
        &handed,
    )?;
    // The opened parts are binders of the tuple type, entered in the scope
    // after the written names, the value and what is handed.
    let opened_from = depth + written.len() + 1 + handed.len();
    luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        first + crosses.len(),
        |check, position, _| {
            let (name, type_, mark) = match position.checked_sub(first) {
                Some(index) => {
                    let at = crosses[index];
                    let crossing_type =
                        check.meetings[meeting].crossing.as_ref().unwrap()[at].type_;
                    let mut replacing: Vec<(&Opening, Value)> = Vec::new();
                    for (group, members) in shared.iter().enumerate() {
                        for (of, part) in members {
                            if *of == at {
                                let value = check.checker.scope.entries()[opened_from + group]
                                    .local
                                    .into();
                                replacing.push((part, value));
                            }
                        }
                    }
                    for (members, value) in &read {
                        for (of, part) in members {
                            if *of == at {
                                replacing.push((part, *value));
                            }
                        }
                    }
                    for (of, part, named) in &tokens {
                        if *of == at {
                            let value = check.checker.scope.entries()[depth + first + named]
                                .local
                                .into();
                            replacing.push((part, value));
                        }
                    }
                    let type_ = written_open(
                        &mut lend!(check, Asking),
                        &mut check.meetings,
                        (meeting, at),
                        crossing_type,
                        &replacing,
                    )?;
                    let mark = check.meetings[meeting]
                        .ends
                        .iter()
                        .filter_map(End::answers)
                        .next()
                        .and_then(|answers| {
                            let held = &answers[at];
                            held.path
                                .is_empty()
                                .then(|| check.checker.scope.mark_of_local(held.local))?
                        });
                    (None, type_, mark)
                }
                None => fields[position],
            };
            let open = crate::writes::value_open(reading, written.len(), position);
            let type_ = rebinding.written(&mut check.checker, type_, level, open)?;
            let name = name.map(|name| check.checker.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    )
}

/// What an end gives once its meeting is decided, where it stood: its
/// value alone, or the tuple of the current values of the names written,
/// its value, the opened parts as they are on its path, and the tokens
/// that cross.
pub(crate) fn give<'s>(
    check: &mut Walking<'s>,
    node: Node,
    given: Given,
    expected: Expected,
) -> Stopping<Typed> {
    if check.meetings[given.meeting].decided.is_none() {
        return crate::meetings::meeting::given_once_decided(check, node, given, expected);
    }
    let Given {
        meeting,
        end,
        value,
    } = given;
    let (written, handed, shared, read, crosses, tuple) = {
        let meeting = &check.meetings[meeting];
        let decided = meeting
            .decided
            .as_ref()
            .ok_or(luminus_rules::Wrong::malformed())?;
        (
            meeting.written.clone(),
            meeting.handed.clone(),
            decided.shared.clone(),
            decided.read.clone(),
            decided.crosses.clone(),
            decided.tuple,
        )
    };
    // An end no value reaches gives what a body with no value gives where
    // the path has ended: the refutation of what can never be built, at
    // the type of the tuple (`language/syntax.md`, `match`, A branch that
    // contradicts).
    match check.meetings[meeting].ends[end] {
        // One whose hypotheses contradict gave it where it stood (`met`).
        End::Refuted => return Err(luminus_rules::Wrong::malformed().into()),
        // Its value was walked as a part where no tuple was asked of an
        // end no value reaches: the refutation stands in its place.
        End::Ended if tuple => {
            if let EndValue::Part(part) = value {
                check.typing().given_up(part);
            }
            return refuted(&mut check.tokens(), node, expected);
        }
        End::Ended | End::Reached(_) => {}
    }
    let value = match value {
        EndValue::Named(local) => local,
        EndValue::Part(part) if !tuple => {
            return luminus_checker_tokens::call::checked::checked(
                &mut check.tokens(),
                node,
                part,
                expected,
            );
        }
        EndValue::Part(_) => return Err(luminus_rules::Wrong::malformed().into()),
    };
    if !tuple {
        let typed = check.typing().variable(Fresh::NEW, value)?;
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            typed,
            expected,
        );
    }
    let mut opened = Vec::with_capacity(shared.len());
    for members in &shared {
        let (at, path) = &members[0];
        opened.push(opened_at(check, meeting, end, (*at, path))?);
    }
    // The opened parts read back are given nothing, but a token whose log
    // they hold is cast to them all the same.
    let opened_parts: Vec<(usize, Opening)> = shared
        .iter()
        .flatten()
        .chain(read.iter().flat_map(|(members, _)| members))
        .cloned()
        .collect();
    for (at, part) in &opened_parts {
        if matches!(part, Opening::Entries(_)) {
            opened_at(check, meeting, end, (*at, part))?;
        }
    }
    let tokens: Vec<(Held, Vec<luminus_checker_asking::heads::Along>)> =
        match &check.meetings[meeting].ends[end] {
            End::Reached(reached) => crosses
                .iter()
                .map(|&at| {
                    (
                        reached.answers[at].clone(),
                        entries_cast(reached, &opened_parts, at),
                    )
                })
                .collect(),
            End::Ended | End::Refuted => Vec::new(),
        };
    let count = written.len() + 1 + handed.len() + opened.len() + tokens.len();
    luminus_checker_tokens::call::checked::tupled(check, expected, count, |check, parameter| {
        let position = parameter.position;
        let after = position.saturating_sub(written.len() + 1);
        let part = if position < written.len() {
            crate::writes::current(check, written[position])?
        } else if position == written.len() {
            check.typing().variable(Fresh::NEW, value)?
        } else if let Some(&one) = handed.get(after) {
            crate::loops::handed::current_standing(check.checker(), one.origin)?
        } else if let Some(&part) = opened.get(after - handed.len()) {
            luminus_checker_asking::unify::written_back(
                &mut check.asking(),
                part,
                parameter.expected,
            )?
        } else {
            let (held, steps) = &tokens[after - handed.len() - opened.len()];
            let token = luminus_checker_tokens::moves::written(&mut check.tokens(), held)?;
            luminus_checker_tokens::call::proof_casts::cast_along(
                &mut check.tokens(),
                node,
                token,
                steps,
            )?
        };
        luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            part,
            parameter.expected,
        )
        .map(luminus_checker_tokens::call::checked::Answer::from)
    })
}

/// The casts that show the index of the token an end leaves for the
/// crossing `at` is, at each of its logs opened as entries, the start
/// joined with what the end added (`log_entries::taken_off`). Where every
/// step converts there are none.
fn entries_cast(
    reached: &Reached,
    opened: &[(usize, Opening)],
    at: usize,
) -> Vec<luminus_checker_asking::heads::Along> {
    let mut steps = Vec::new();
    for (of, part) in opened {
        if let (true, Opening::Entries(log)) = (*of == at, part)
            && let Some(taken) = &reached.entries[at][*log]
        {
            steps.extend(taken.steps.iter().cloned());
        }
    }
    steps
}

/// The refutation an end no value reaches gives at the type expected,
/// as a body with no value gives it there: a `match` with no branch,
/// after which the path ends (`block.rs`, `refuted_body`).
pub(super) fn refuted(
    check: &mut Tokens<'_, '_>,
    node: Node,
    expected: Expected,
) -> Stopping<Typed> {
    match luminus_checker_tokens::call::called::refuted_body(check, node, expected, true)? {
        Some(typed) => luminus_checker_tokens::call::checked::checked(check, node, typed, expected),
        None => Err(luminus_checker_tokens::call::called::no_value(check, node)),
    }
}

/// What the tuple of a decided meeting opens into in front, after the
/// written names and the value: none for each opened part, and for each
/// token that crosses, the local it stands for where it is an outside
/// token read by a name.
pub(crate) fn opened_fields<'s>(
    check: &Walking<'s>,
    meeting: usize,
) -> Vec<Option<luminus_checker_asking::heads::Handed<'s>>> {
    let meeting = &check.meetings[meeting];
    let Some(decided) = meeting.decided.as_ref() else {
        return Vec::new();
    };
    let mut fields: Vec<Option<luminus_checker_asking::heads::Handed<'s>>> =
        meeting.handed.iter().copied().map(Some).collect();
    fields.extend(vec![
        None;
        decided.shared.len() + usize::from(decided.unreached)
    ]);
    for &at in &decided.crosses {
        let crossing = &meeting.crossing.as_ref().unwrap()[at];
        let outside = match &crossing.outside {
            Some((local, path)) if path.is_empty() => Some(*local),
            _ => crossing.origin,
        };
        fields.push(match outside {
            Some(local) => {
                let local = &local;
                let origin = check.checker.scope.origin_of(*local);
                let name = check
                    .checker
                    .scope
                    .locals()
                    .get(local)
                    .map(|&binder| check.checker.scope.binders()[binder as usize].level as usize)
                    .and_then(|level| {
                        let name = check.checker.scope.entries().get(level)?.name?;
                        (check.checker.scope.find_depth(name) == Some(level)).then_some(name)
                    });
                Some(luminus_checker_asking::heads::Handed {
                    origin,
                    name,
                    token: true,
                    cell: false,
                })
            }
            _ => None,
        });
    }
    fields
}

/// Whether a decided meeting gives the tuple; a meeting not decided yet
/// is taken to.
pub(crate) fn gives_tuple(check: &Walking<'_>, meeting: usize) -> bool {
    check.meetings[meeting]
        .decided
        .as_ref()
        .is_none_or(|decided| decided.tuple)
}

/// Whether a meeting is decided.
pub(crate) fn is_decided(check: &Walking<'_>, meeting: usize) -> bool {
    check.meetings[meeting].decided.is_some()
}

/// The result of a loop's join point whose result is the meeting's: an
/// unknown under its binders, solved once the meeting is decided to what
/// it decides, written over the binders in place of the locals they
/// stand for (`writes.rs`, `Rebinding`).
pub(crate) fn read_under(
    meetings: &mut crate::meetings::meeting::Meetings<'_>,
    meeting: usize,
    (unknown, rebinding): (Unknown, luminus_checker_asking::heads::Rebinding),
    (level, open): (luminus_checker_asking::heads::WriterLevel, usize),
) {
    let inner = Inner {
        unknown,
        rebinding,
        level,
        open,
    };
    meetings.change(meeting, |at| {
        at.inner.push(inner);
        ((), Change::InnerPushed)
    });
}
