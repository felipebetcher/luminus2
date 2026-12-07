//! The entry of a loop, a path of the loop: its invariants are found in
//! front of the statement before the body is walked, so a token one takes
//! is spent there and not carried, and the binder of each stands for what
//! the entry found (`entry_invariants`). A local with an address the loop
//! writes is no written variable: the value of its cell is one, erased,
//! and the access to the cell holds it (`with_cells`). An `unbounded`
//! loop where code runs carries what its thread owes with nothing owed
//! (`owed_at_entry`). The call at the entry comes once every exit is
//! walked (`call_loop_at_entry`).
//!
//! Time: O(the invariants and what the loop carries), once for each
//! loop.

use crate::calls::written::call_with;
use crate::functions::signatures::SourceBinders;
use crate::loops::calls::opened_operand;
use crate::loops::in_work::InWork;
use crate::walk::root::Walking;
use crate::writes::{carried_operand, current, type_of, written_by};
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::function_drivers::Item;
use luminus_checker_unification::heads::{Handed, Rebinding, WriterLevel, local_of, standing};
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{BinderPart, DefaultPart, Fresh, Held, Typed, Value};

/// The invariants of a loop at its entry (`language/values.md`, `loop`,
/// Invariants), found before the body is walked, so that a token the
/// entry gives one is spent there and the loop does not carry it.
///
/// Their telescope is walked once, as the tuple type of the written
/// variables, erased, then the invariants: each invariant's type is read
/// over the written variables as fields, so what it proves of them, as a
/// hole in it, holds for any values (`Entry`). At the entry the tuple is
/// given the current values and each invariant left out is found there as
/// a binder with `= _` is; it is bound in front of the statement and
/// opened into locals with no name. The join point's invariants are the
/// same types given its binders (`signature`). Time: the telescope once,
/// and the call of a tuple.
pub(super) fn entry_invariants<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    invariants: &[Item],
    owed: Option<&luminus_checker_unification::token_requests::Held>,
) -> Stopping<Option<Entry>> {
    if invariants.is_empty() {
        return Ok(None);
    }
    let source = SourceBinders::new(check, invariants);
    let rebinding = Rebinding::of(check.asking().checker, written, false, &[])?;
    let level = WriterLevel::now(&check.asking());
    let count = written.len() + invariants.len();
    // The tuple's type, and the tuple, are settled before the body: what
    // waits in them is taken up here.
    let ended = crate::statement_end::ends::ended(check, |check| {
        let typed = luminus_checker_unification::function_drivers::tuple_type_driven(
            check,
            count,
            |check, position, _| match written.get(position) {
                Some(name) => {
                    let type_ = type_of(check, name)?;
                    let type_ = rebinding.written(&mut check.checker, type_, level, position)?;
                    let name = Some(check.checker.rules.name(name));
                    Ok(BinderPart {
                        name,
                        mark: Some(luminus_rules::terms::Class::Ghost),
                        constant: false,
                        type_,
                    })
                }
                None => {
                    let at = position - written.len();
                    let part = source.binder(check, at)?;
                    invariant_erased(check.checker(), &part, invariants[at])?;
                    Ok(part)
                }
            },
            |check, position, _, asked| match position.checked_sub(written.len()) {
                None => Ok(DefaultPart::Written),
                Some(at) => Ok(match source.default(check, at, asked)? {
                    DefaultPart::Written => DefaultPart::Found,
                    other @ (DefaultPart::Found | DefaultPart::Given(_)) => other,
                }),
            },
            |check, position, local| match written.get(position) {
                Some(name) => {
                    let mark = Some(luminus_rules::terms::Class::Ghost);
                    check.checker.scope.enter_marked(Some(*name), local, mark);
                }
                None => source.bound(check, position - written.len(), local),
            },
        );
        let typed = typed?;
        let shape = check.typing().value(&typed)?;
        let expected = check.typing().as_expected(&typed)?;
        let whole = crate::blocks::binding::bind_walked_value(check, node, &mut |check| {
            let weak = check
                .checker
                .rules
                .converting()
                .weak_head(expected.type_())?;
            let telescope = check.typing().open(weak)?;
            let signs = check.checker.rules.converting().signature(&telescope)?;
            let left_out: Vec<bool> = (0..count)
                .map(|position| position >= written.len())
                .collect();
            let last = luminus_checker_tokens::call::given_last(
                &mut check.asking(),
                &telescope,
                &left_out,
                &[],
            )?;
            let step = check.typing().tuple(Fresh::NEW, expected, count)?;
            luminus_checker_tokens::call::checked::driven(check, last, step, |check, parameter| {
                let position = parameter.position;
                if let Some(name) = written.get(position) {
                    let part = current(check, name)?;
                    return luminus_checker_tokens::call::checked::checked(
                        &mut check.tokens(),
                        node,
                        part,
                        parameter.expected,
                    )
                    .map(luminus_checker_tokens::call::checked::Answer::from);
                }
                // What the thread owes is the token the entry found.
                let at = position - written.len();
                if let (Some(Item::Stated(..)), Some(held)) = (invariants.get(at), owed) {
                    let part = luminus_checker_tokens::moves::written(&mut check.tokens(), held)?;
                    return luminus_checker_tokens::call::checked::checked(
                        &mut check.tokens(),
                        node,
                        part,
                        parameter.expected,
                    )
                    .map(luminus_checker_tokens::call::checked::Answer::from);
                }
                crate::calls::entries::argument(check, node, None, parameter, &signs[position])
            })
        })?;
        Ok((shape, whole))
    })?;
    let (shape, whole) = ended;

    let opened = crate::blocks::binding::opened_statement(check, whole, &vec![None; count])?;
    Ok(Some(Entry {
        shape,
        whole,
        found: opened[written.len()..].to_vec(),
    }))
}

/// What an `unbounded` loop carries of what its thread owes, where code
/// runs (`language/syntax.md`, May not end): `Obligations(thread, .Nil)`,
/// the thread found, asked of the search at the entry with its moves
/// written in front, and the token that answered. None where nothing
/// runs, where the run plays no `Obligations`, and where no token
/// answers: the loop is then written without it, and the rule of a
/// join point that may not end says what is owed (LUS4018). O(one
/// request).
// tidy(forces_wait paths_meet): the entry of a loop is a path of its meeting (`language/values.md`,
// The carried type)
pub(super) fn owed_at_entry(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
) -> Stopping<Option<(Value, luminus_checker_unification::token_requests::Held)>> {
    use luminus_checker_state::checker::Tried;
    use luminus_names::role_table::Role;
    if check
        .checker
        .rules
        .count_kept()
        .position_here()
        .nothing_runs()
        || check.checker.members.offered(Role::Obligations).is_none()
    {
        return Ok(None);
    }
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let Some(former) = luminus_checker_unification::library::offered_value(
            &mut check.asking(),
            Role::Obligations,
        )?
        else {
            return Ok(Tried::GivenUp(()));
        };
        let Some(declared) = check.typing().type_of_value(former)? else {
            return Ok(Tried::GivenUp(()));
        };
        // `Obligations(thread, owed)`: the thread is found, and the list
        // owed is the empty one at the type of its binder.
        let mut telescope = check.checker.rules.converting().telescope(declared)?;
        let thread_type = check.checker.rules.converting().parameter(&telescope)?;
        let thread_type = check.checker.rules.writing().written_typed(thread_type)?;
        let expected = check.typing().as_expected(&thread_type)?;
        let (_, thread) = luminus_checker_unification::unify::unknown_at(
            check.checker(),
            expected,
            at_node(node),
            luminus_checker_state::unknowns::Purpose::Part,
        )?;
        let thread = check.typing().value(&thread)?;
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            thread,
        )?;
        let list = check.checker.rules.converting().parameter(&telescope)?;
        let empty = luminus_rules::enumerations::ListForm::Nil.number();
        let Some(nothing) = luminus_checker_unification::unify::constructor_fields(
            &mut check.asking(),
            list,
            empty,
            &[],
        )?
        .and_then(|at| at.value) else {
            return Ok(Tried::GivenUp(()));
        };
        let Some(type_) = luminus_checker_unification::library::offered_applied(
            &mut check.asking(),
            Role::Obligations,
            &[thread, nothing],
        )?
        else {
            return Ok(Tried::GivenUp(()));
        };
        Ok(
            match luminus_checker_tokens::search::answer(
                &mut check.tokens(),
                (
                    node,
                    luminus_checker_tokens::waits::stages::Boundary::paths_meet(),
                ),
                type_,
                (None, &[]),
            )? {
                Some(held) => Tried::Kept((type_, held)),
                None => Tried::GivenUp(()),
            },
        )
    })?;
    Ok(match tried {
        Tried::Kept(found) => Some(found),
        Tried::GivenUp(()) => None,
    })
}

/// What the entry of a loop found of its invariants (`entry_invariants`):
/// the tuple type of the written variables and the invariants, the local
/// of the tuple, and a local for each invariant.
pub(super) struct Entry {
    pub(super) shape: Value,
    pub(super) whole: luminus_rules::Local,
    pub(super) found: Vec<luminus_rules::Local>,
}

/// The type of the invariant at `at` of a loop, read over the binders
/// before it (`Entry`): the entry's telescope given the written variables
/// at the binders that hold them, from `depth` of the scope, and the
/// invariants before it at theirs, from `invariants`.
pub(super) fn invariant_type(
    check: &mut Asking<'_, '_>,
    shape: Value,
    (written, depth): (usize, usize),
    (invariants, at): (usize, usize),
) -> Stopping<Value> {
    let weak = check.checker.rules.converting().weak_head(shape)?;
    let mut telescope = check.typing().open(weak)?;
    let given = (0..written).map(|position| depth + position);
    let before = (0..at).map(|position| invariants + position);
    for place in given.chain(before) {
        let local = check.checker.scope.entries()[place].local;
        luminus_checker_unification::unify::give_fitted(check, &mut telescope, local.into())?;
    }
    Ok(check.checker.rules.converting().parameter(&telescope)?)
}

/// An invariant runs nothing: a value that runs is a written variable
/// (LUS2022).
// tidy(waits stop_waits): an invariant whose class waits is judged by the rules once it is known,
// as every binder of the loop's function
fn invariant_erased(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    part: &BinderPart,
    item: Item,
) -> Stopping<()> {
    let type_ = check.typing().value(&part.type_)?;
    // One whose class waits is judged by the rules once it is known, as
    // every binder of the loop's function is.
    match check.rules.converting().held(part.mark, type_, Held::Linear).decided() {
        Ok(Ok(Held::Ghost | Held::Tracked)) | Err(Stop::Waits(_)) => Ok(()),
        Ok(Ok(Held::Free | Held::Linear)) => Err(check.error_found_by(
            Code::DefaultDoesNotFit,
            "values.md#loop",
            at_node(item.node()),
            Message::new(
                "an invariant does not run: a value that runs is a local bound before the loop and written in its body",
            ),
        )),
        Ok(Err(refused)) => Err(refused.wrong().into()),
        Err(stop) => Err(stop),
    }
}

/// The current values of the written variables and of what is carried,
/// the first binders of a loop's join point, by their places: a value
/// carried with parts is the token its path recorded where `answered`
/// has one (`luminus_checker_unification`, `heads.rs`).
pub(super) fn handed_operands<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    carried: &[Handed<'s>],
    answered: &[luminus_checker_unification::heads::Answered],
    progressed: Option<&crate::termination::servers::Progressed>,
) -> Stopping<Vec<Operand>> {
    let mut operands: Vec<Operand> = Vec::new();
    for name in written {
        let part = current(check, name)?;
        operands.push(Operand::Walked { node, part });
    }
    for (index, &handed) in carried.iter().enumerate() {
        let operand = match answered.iter().find(|answer| answer.carried == index) {
            // The `Effects` of a turn of a server loop is cast as the head
            // casts the token to what the turn did in front of the index
            // at the head of the turn, goes through `progressed`, and is
            // cast on to the binder's.
            Some(answer) if progressed.is_some_and(|turn| turn.carried == index) => {
                let (to_the_turn, past) = answer
                    .casts
                    .split_at(progressed.map_or(0, |turn| turn.casts));
                let token = luminus_rules::Typing::part_apart(check, |check| {
                    let token =
                        luminus_checker_tokens::moves::written(&mut check.tokens(), &answer.held)?;
                    luminus_checker_tokens::call::proof_casts::cast_along(
                        &mut check.tokens(),
                        node,
                        token,
                        to_the_turn,
                    )
                })?;
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let given = match progressed {
                        Some(turn) => crate::termination::servers::given(check, node, turn, token)?,
                        None => token,
                    };
                    luminus_checker_tokens::call::proof_casts::cast_along(
                        &mut check.tokens(),
                        node,
                        given,
                        past,
                    )
                })?;
                Operand::Walked { node, part }
            }
            Some(answer) => {
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let token =
                        luminus_checker_tokens::moves::written(&mut check.tokens(), &answer.held)?;
                    luminus_checker_tokens::call::proof_casts::cast_along(
                        &mut check.tokens(),
                        node,
                        token,
                        &answer.casts,
                    )
                })?;
                Operand::Walked { node, part }
            }
            None => carried_operand(check.checker(), node, handed)?,
        };
        operands.push(operand);
    }
    Ok(operands)
}

/// The call of a loop where it is written: its written variables and what
/// it carries as they are before it, and its invariants as the entry found
/// them (`entry_invariants`).
// tidy(forces_wait paths_meet): the call of a loop at its entry, once every exit is walked, reads
// the class of the result they fixed
pub(super) fn call_loop_at_entry<'s>(
    check: &mut Walking<'s>,
    node: Node,
    join: InWork<'s>,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    entry: &[luminus_rules::Local],
) -> Stopping<Typed> {
    let local = join.join;
    // Every exit is walked: the class of the join point's result the rule
    // of the call reads is what they fixed, pressed where paths meet, and
    // LUS2002 where nothing fixes it (`language/syntax.md`, A loop's type).
    let join_type = check.checker.rules.local_type(local);
    let at = luminus_checker_tokens::waits::stages::Boundary::paths_meet();
    luminus_checker_tokens::waits::stages::pressed(check, at, |check| {
        match check.checker.rules.counting().verdict_waits(join_type)? {
            Some(on) => Err(luminus_checker_state::checker::waits(on)),
            None => Ok(()),
        }
    })?;
    // The entry gives a value carried with a log cast to `join(t0, unit)`
    // where that does not convert, as a call casts its own.
    let mut answered = Vec::new();
    if let Some(head) = join.head {
        for (index, steps) in
            luminus_checker_unification::heads::entry_casts(&mut check.asking(), head)?
        {
            let handed = carried[index];
            if crate::writes::searched(&mut check.checker, handed)? {
                continue;
            }
            let local = standing(&check.checker, handed)?;
            let type_ = check.checker.rules.local_type(local);
            let held = luminus_checker_unification::token_requests::Held {
                local,
                path: Vec::new(),
                type_,
            };
            answered.push(luminus_checker_unification::heads::Answered {
                carried: index,
                held,
                casts: steps,
                turned: None,
            });
        }
    }
    let mut operands = handed_operands(check, node, written, carried, &answered, None)?;
    if let Some(head) = join.head {
        operands.insert(
            written.len(),
            opened_operand(&check.asking, node, head, None),
        );
    }
    for &invariant in entry {
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.typing().variable(Fresh::NEW, invariant)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    let subject = check.checker.rules.counting().subject();
    let function = check.typing().variable(Fresh::NEW, local)?;
    call_with(check, node, function, subject, operands, None)
}

/// What a loop carries, with the value of each cell it writes before the
/// access to the cell (`language/values.md`, `loop`, Locals of the
/// body): a write to a local with an address writes its access, whose
/// content then differs at each call, so the content is
/// `.Initialized(v)` over an erased binder `v` the loop writes, as a
/// written variable. O(the cells written times what is carried).
pub(super) fn with_cells<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut carried: Vec<Handed<'s>>,
) -> Stopping<Vec<Handed<'s>>> {
    for written in written_by(&mut check.checker.here, &mut check.statement_walk, node) {
        let name = written.name;
        let Some((at, _)) = local_of(&check.checker.scope, name) else {
            continue;
        };
        if crate::places::cells::cell_of(&check.cells, at).is_none() {
            continue;
        }
        let mut found = None;
        for (index, &handed) in carried.iter().enumerate() {
            if !handed.token {
                continue;
            }
            let local = standing(&check.checker, handed)?;
            let type_ = check.checker.rules.local_type(local);
            if let Some(address) =
                luminus_checker_tokens::search::address::access_address(check.checker(), type_)?
                && check
                    .asking()
                    .converts_where_it_stands(address, Value::local(at))?
            {
                found = Some(index);
                break;
            }
        }
        if let Some(index) = found {
            let cell = Handed {
                origin: at,
                name: None,
                token: false,
                cell: true,
            };
            carried.insert(index, cell);
        }
    }
    Ok(carried)
}

/// Each local that holds a token at a field, opened in front of the loop
/// into names (`in_front::opened_local`), as a pattern takes it apart
/// (`language/tokens.md`, Opening): the pieces of a record are tokens
/// of their own, so the loop carries each field still held as a whole
/// local, and none that a use spent before it, whose name is spent with
/// it (`live_held`). The local is then the constructor of those names.
/// A field that holds a record of tokens in turn is opened by the next
/// pass. Where no statement stands in front, or the local is a cell, has
/// a value or is of a `type` whose constructor this module does not see,
/// it is handed as it stands; and so where the body reads it by name,
/// since the body would read it as the constructor of the names outside
/// and not of the loop's binders (`named`). A written variable is no
/// token the loop carries, and is left whole (`written`). Time: O(the
/// tokens held) for each depth of fields opened, beside the fields
/// written.
pub(super) fn opened_at_entry(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    cells: &mut crate::places::cells::Cells,
    named: &[&str],
    written: &[luminus_rules::Local],
) -> Stopping<()> {
    let mut tried: Vec<luminus_rules::Local> = Vec::new();
    loop {
        let mut opened = false;
        for (_, held) in luminus_checker_unification::unify::live_held(&mut check.asking())? {
            let local = held.local;
            if held.path.is_empty() || tried.contains(&local) || written.contains(&local) {
                continue;
            }
            tried.push(local);
            if check
                .checker
                .rules
                .converting()
                .local_value(local)
                .is_some()
                || crate::places::cells::cell_of(&*cells, local).is_some()
                || named.iter().any(|name| {
                    local_of(&check.checker.scope, name).is_some_and(|(at, _)| at == local)
                })
            {
                continue;
            }
            let type_ = check.checker.rules.local_type(local);
            let weak = check.checker.rules.converting().weak_head(type_)?;
            if luminus_checker_unification::unify::private_constructor(&mut check.asking(), weak)? {
                continue;
            }
            let Some((fields, _)) =
                luminus_checker_report::printer::field_signs(check.checker, type_)
                    .refused_as_none()?
                    .flatten()
            else {
                continue;
            };
            opened |= luminus_checker_tokens::in_front::opened_local(
                &mut check.tokens(),
                local,
                fields.count,
            )?
            .is_some();
        }
        if !opened {
            return Ok(());
        }
    }
}
