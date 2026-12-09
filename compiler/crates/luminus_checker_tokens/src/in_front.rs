//! Writing in front of the statement in work (`luminus_checker`, `bound_in_front.rs`, where the
//! account is): a statement bound in front (`write_in_front`, `bind`,
//! `bound_local`, `bound`, `bound_as`), one reserved for a part that
//! waits (`reserved_local`), a local opened into names (`opened`,
//! `opened_local`, `taken_apart`), the front a body is (`body`, `take`,
//! `put`), and the names of the environment of a lambda reserved in
//! front (`in_force`, `through`; `luminus_checker`, `environment.rs`).
//!
//! Time: O(1) for each statement written, beside its type written back.

use crate::call::checked::stand_at;
use crate::view::Tokens;
use crate::view::TokensKept;
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::text;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::waited::{Reader, Waited};
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::terms::Class;
use luminus_rules::terms::Unknown;
use luminus_rules::{
    Began, Expected, Fresh, Local, RestStep, Sequence, SplitStep, StatementDepth, Typed, Value,
};

/// Walks the body of a function or of a branch as a front: where a part
/// of it is bound in front, the body is the sequence of those names over
/// its value. `ends` is the part in work the body ends, where it ends
/// one.
pub fn body<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    (expected, ends): (Expected, Option<usize>),
    walk: impl FnOnce(&mut L) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let run = &mut check.tokens();
    let depth = run.checker.scope.entries().len();
    let begun = check.checker().rules.counting().statement_depth();
    let (front, walked) =
        crate::view::framed(check, Front::Body(expected, begun, ends, false), walk)?;
    let typed = walked?;
    match front {
        Front::Writing(writing) => writing.finish(&mut check.tokens(), depth, typed),
        Front::Body(..) | Front::Closed => Ok(typed),
    }
}

/// Runs `walk` with `writing` the sequence in work, the front of what
/// it walks, and hands the sequence back once `walk` answers, on every
/// path (`framed`), with the answer.
pub fn in_sequence<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    writing: Writing<'s>,
    walk: impl FnOnce(&mut L) -> T,
) -> Stopping<(Writing<'s>, T)> {
    let (front, answer) = crate::view::framed(check, Front::Writing(writing), walk)?;
    let Front::Writing(writing) = front else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok((writing, answer))
}

/// Writes a statement in front of the statement in work, which began at
/// `depth` (`Check::in_front`), by `write`, given `part`. O(1) beside
/// `write`.
pub fn write_in_front<'s, L: crate::view::HoldsTokens<'s>, P, T>(
    check: &mut L,
    depth: StatementDepth,
    part: P,
    write: impl FnOnce(&mut L, P) -> T,
) -> T {
    luminus_rules::Typing::in_front(check, depth, |check| write(check, part))
}

/// Takes the sequence of the innermost front, to add a statement to it.
/// The front is closed until `put` gives the sequence back.
/// Whether a part walked where nothing runs may be bound in front of the
/// statement in work of the innermost front: one where nothing runs, the
/// part in no type of it (`Check::erased_in_front_of`).
pub fn erased_statement_here(check: &Tokens<'_, '_>) -> bool {
    let depth = match check.tokens.frames.last::<Front>() {
        Some(Front::Writing(writing)) => &writing.statement,
        Some(Front::Body(_, begun, _, _)) => begun,
        Some(Front::Closed) | None => return false,
    };
    check.checker.rules.count_kept().erased_in_front_of(depth)
}

/// Whether a part walked now, where nothing is counted, stands in a
/// statement of the innermost front where something is
/// (`Check::erased_in_counted`): it binds no statement in front of that
/// one, and stands in a sequence of its own, as a block's value with
/// statements of its own does.
pub fn erased_in_counted_statement(check: &Tokens<'_, '_>) -> bool {
    let depth = match check.tokens.frames.last::<Front>() {
        Some(Front::Writing(writing)) => &writing.statement,
        Some(Front::Body(_, begun, _, _)) => begun,
        Some(Front::Closed) | None => return false,
    };
    check.checker.rules.count_kept().erased_in_counted(depth)
}

/// Walks a part in a sequence of its own, of the type `expected` where
/// one is: what it binds in front stands in that sequence, and the
/// sequence is the part's value. O(1) beside `walk`.
pub fn in_own_sequence<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    expected: Option<Expected>,
    walk: impl FnOnce(&mut L, Option<Expected>) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let depth = check.tokens().checker.scope.entries().len();
    let writing = Writing::new(&mut check.tokens(), 1, expected);
    let (writing, walked) = in_sequence(check, writing, |check| walk(check, expected))?;
    writing.finish(&mut check.tokens(), depth, walked?)
}

/// Runs `write` with the sequence in work taken out of its front, to
/// write a statement in front of the statement in work, and puts it back
/// once `write` answers, on every path (`take`, `put`, private to this
/// module). Where no sequence stands in front, `write` is not run and
/// `given` comes back. O(1) beside `write`.
pub fn with_sequence<'s, L: crate::view::HoldsTokens<'s>, P, T>(
    check: &mut L,
    given: P,
    write: impl FnOnce(&mut L, &mut Writing<'s>, P) -> T,
) -> InFront<T, P> {
    let Some(mut writing) = take(&mut check.tokens()) else {
        return InFront::NoneStands(given);
    };
    let answer = write(check, &mut writing, given);
    put(check.tokens().tokens, writing);
    InFront::Written(answer)
}

/// What `with_sequence` answers.
pub enum InFront<T, P> {
    /// What the statement written in front answered.
    Written(T),
    /// No sequence stands in front: what was given, back.
    NoneStands(P),
}

/// The sequence in work, taken to write a statement in front, and put
/// back once it is (`put`). What the rules write into the sequence
/// meanwhile is the sequence's; an attempt given up takes it back to
/// where it was taken, by the sequence's mark, and a body that had bound
/// no name to a body again. O(1).
fn take<'s>(check: &mut Tokens<'_, 's>) -> Option<Writing<'s>> {
    let front = check.tokens.frames.change_last::<Front, Front>(|front| {
        let taken = std::mem::replace(front, Front::Closed);
        let back: Box<dyn FnOnce(&mut Front<'s>) + 's> = match &taken {
            Front::Writing(writing) => {
                let (mark, names) = (writing.sequence.mark(), writing.in_statement.len());
                Box::new(move |front| {
                    if let Front::Writing(writing) = front {
                        writing.sequence.back(mark);
                        writing.in_statement.truncate(names);
                    }
                })
            }
            Front::Body(expected, begun, ends, lent) => {
                let (expected, begun, ends, lent) = (*expected, begun.clone(), *ends, *lent);
                Box::new(move |front| *front = Front::Body(expected, begun, ends, lent))
            }
            Front::Closed => Box::new(|_| {}),
        };
        (taken, back)
    })?;
    match front {
        Front::Writing(writing) => Some(writing),
        Front::Body(expected, begun, ends, lent) => {
            let mut writing = Writing::new(check, 1, Some(expected));
            writing.statement = begun;
            writing.ends = ends;
            writing.lent = lent;
            Some(writing)
        }
        Front::Closed => None,
    }
}

fn put<'s>(check: &mut TokensKept<'s>, writing: Writing<'s>) {
    check.frames.change_last::<Front, ()>(|front| {
        *front = Front::Writing(writing);
        ((), Box::new(|_| {}))
    });
}

/// Binds a part in front of the statement in work whatever its verdict,
/// as a new value where it gives one, and answers its name: a part the
/// statement then opens by its name. None where no sequence stands to
/// take the statement.
pub fn bound_local(
    check: &mut Tokens<'_, '_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<Option<luminus_rules::Local>> {
    let Some(mut writing) = take(check) else {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(None);
    };
    let bound = bind(check, &mut writing, (node, began, None), typed, false);
    put(check.tokens, writing);
    let local = bound?;
    stand_at(check.checker, at_node(node));
    Ok(Some(local))
}

/// Binds a part in front of the statement in work whatever its verdict,
/// named in messages by `text`, the walk standing at `stands` after where
/// it is one: the name, none where no sequence stands to take the
/// statement (`waiting.rs`, `place_written`).
pub(crate) fn bound_as(
    check: &mut Tokens<'_, '_>,
    (text, stands): (&str, Option<luminus_names::names::At>),
    began: Began,
    typed: Typed,
) -> Stopping<Option<luminus_rules::Local>> {
    let Some(mut writing) = take(check) else {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(None);
    };
    let bound = bind_as(
        check,
        &mut writing,
        (text.to_owned(), began, None),
        typed,
        false,
    );
    put(check.tokens, writing);
    let local = bound?;
    if let Some(at) = stands {
        stand_at(check.checker, at);
    }
    Ok(Some(local))
}

/// Where the statement in work began, in the innermost front that takes
/// a statement; none where none does.
pub(crate) fn statement_began(tokens: &TokensKept<'_>) -> Option<StatementDepth> {
    match tokens.frames.last::<Front>()? {
        Front::Writing(writing) => Some(writing.statement.clone()),
        Front::Body(_, begun, _, _) => Some(begun.clone()),
        Front::Closed => None,
    }
}

/// A part bound in front of the statement in work and opened there into
/// `count` names with none written, or bound as one name where `count`
/// is 1 and it gives no tuple: what a call gives back comes into scope,
/// where the search for tokens finds it. None where no sequence stands to
/// take the statement.
pub fn opened(
    check: &mut Tokens<'_, '_>,
    node: Node,
    began: Began,
    typed: Typed,
    count: usize,
) -> Stopping<Option<Vec<luminus_rules::Local>>> {
    let tuple = check
        .checker
        .rules
        .converting()
        .settled_head(typed.type_())?
        .tuple_type()
        .is_some();
    let Some(local) = bound_local(check, node, began, typed)? else {
        return Ok(None);
    };
    if !tuple {
        return Ok(Some(vec![local]));
    }
    opened_names(check, Some(at_node(node)), local, count)
}

/// A local of a tuple type, bound in front of the statement in work,
/// opened there into `count` names with none written (`opened_local`),
/// the walk standing at `at` again after, where it is one: the names, none where no
/// sequence stands to take the statement.
pub(crate) fn opened_names(
    check: &mut Tokens<'_, '_>,
    at: Option<luminus_names::names::At>,
    local: luminus_rules::Local,
    count: usize,
) -> Stopping<Option<Vec<luminus_rules::Local>>> {
    let Some(bindings) = opened_local(check, local, count)? else {
        return Ok(None);
    };
    if let Some(at) = at {
        stand_at(check.checker, at);
    }
    Ok(Some(bindings))
}

/// Opens, in front of the statement in work, a local of a record or a
/// tuple into `count` names with none written (`Check::open_statement`):
/// a local with no value is then defined as the constructor of its names,
/// so a path of it reads the name of its field, a variable a `match` then
/// refines as it stands (`language/syntax.md`, Refinement). The names;
/// none where no sequence stands to take the statement, and where the walk
/// is in a type or an erased part of a statement that runs, which has no
/// statement in front (`erased_statement_here`): there the local may be a
/// binder of that type, which stands nowhere in front. O(the fields).
// tidy(decides write_in_front): a local opened in front into names for its fields: a call bound in
// front, the tokens it gives back into scope, and a record on the path a `match` reads, of the
// program or of the search, so that the path is refined as it stands; and the statement reserved
// for the moves of a request that waits
pub fn opened_local(
    check: &mut Tokens<'_, '_>,
    local: luminus_rules::Local,
    count: usize,
) -> Stopping<Option<Vec<luminus_rules::Local>>> {
    if check.checker.rules.count_kept().position_here().in_type() && !erased_statement_here(check) {
        return Ok(None);
    }
    let Some(mut writing) = take(check) else {
        return Ok(None);
    };
    writing.reserve(check, count);
    let mut bindings = Vec::with_capacity(count);
    let statement = writing.statement.clone();
    let outcome = write_in_front(check, statement, (), |check, ()| {
        let subject = check.checker.rules.counting().subject();
        let whole = check.typing().variable(Fresh::NEW, local)?;
        let whole = crate::call::checked::inferred_here(&mut check.checker.rules, whole)?;
        bindings = check.typing().open_statement(
            &mut writing.sequence,
            whole,
            &subject,
            &vec![None; count],
        )?;
        Ok::<_, Stop>(())
    });
    for binding in &bindings {
        writing.entered(check, None, *binding);
    }
    put(check.tokens, writing);
    outcome?;
    Ok(Some(bindings))
}

/// Takes apart, in front of the statement in work, a local of a `type`
/// by the constructor of that number, the one its type leaves: an
/// equation the checker was given, as the `same` of a read, so that what
/// its unification learns, the value read being the content, holds to
/// the end of the sequence (`language/memory.md`, A cell and its
/// content), or a `tracked` value the search opens (`luminus_checker_tokens`). Nothing
/// where no sequence with a type stands to take the statement, since only
/// a sequence of a known type holds one. The answer says whether it was.
// tidy(decides write_in_front): the equation a read gives, taken apart in front so that the value
// read is the content
pub fn taken_apart(
    check: &mut Tokens<'_, '_>,
    node: Node,
    proof: luminus_rules::Local,
    constructor: luminus_rules::terms::ConstructorNumber,
) -> Stopping<bool> {
    // The statement unifies the indices of the proof's type with the
    // constructor's where it stands, and cannot wait: what that reads of
    // a part of a loop's head is kept first, by the same unification run
    // as a probe, which writes nothing (`heads::refusing_where_it_stands`).
    // A refusal is the rule's to say.
    let type_ = check.checker.rules.local_type(proof);
    let environment = check.checker.rules.writer().environment_now();
    let probed = luminus_checker_asking::heads::where_it_stands(check, |check| {
        let asked = (type_, Value::local(proof), constructor, environment);
        // A refusal is the rule's to say where the statement is written.
        luminus_rules::Typing::probing(check, asked, |_, _| ()).refused_as_none()?;
        Ok(())
    });
    // What the probe still waits on, the rule reads again where the
    // statement is written, and waits on there: the probe only keeps
    // the parts of a head the door reaches.
    Waited::read_again_by(probed, check.checker, Reader::Rule)?;
    let Some(mut writing) = take(check) else {
        return Ok(false);
    };
    if writing.sequence.expected().is_none() {
        put(check.tokens, writing);
        return Ok(false);
    }
    let mut bindings = Vec::new();
    let statement = writing.statement.clone();
    let outcome = write_in_front(check, statement, (), |check, ()| {
        // It takes the proof apart here, so it reads the indices of its type
        // where it stands (`alone`).
        crate::in_front::alone(check, check.checker.rules.local_type(proof))?;
        let subject = check.checker.rules.counting().subject();
        let whole = check.typing().variable(Fresh::NEW, proof)?;
        let whole = crate::call::checked::inferred_here(&mut check.checker.rules, whole)?;
        let sequence = &mut writing.sequence;
        let asking = check.typing().take_statement(
            sequence,
            whole,
            subject,
            constructor,
            Vec::new(),
            false,
        )?;
        // A proof taken apart where it stands is refined in the type
        // expected as a variable is: the motive reads nothing of it.
        let motive = luminus_rules::Motive::Constant(asking.expected());
        let stated = asking.answer(&mut check.typing(), motive)?;
        let step = luminus_checker_asking::unify::next(&mut check.asking(), stated)?;
        // It has no other branch: the type leaves one constructor.
        let SplitStep::Ends(rest) = step else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let mut step = rest.bind(&mut check.typing(), sequence, Vec::new())?;
        loop {
            step = match step {
                RestStep::AsksHypothesis(asking) => {
                    let stated = crate::search::motives::stated(check, node, &asking.hypothesis())?;
                    asking.answer(&mut check.typing(), sequence, stated)?
                }
                RestStep::Bound(bound) => {
                    bindings = bound;
                    return Ok::<_, Stop>(());
                }
            }
        }
    });
    for binding in &bindings {
        writing.entered(check, None, *binding);
    }
    put(check.tokens, writing);
    outcome?;
    Ok(true)
}

/// Binds a part in front of the statement in work whatever it gives,
/// and answers its name: an operator of the machine is bound so, and its
/// equation is then a field of a name in scope
/// (`language/values.md`, Hoisting). None where no sequence stands to
/// take the statement.
pub fn bound(
    check: &mut Tokens<'_, '_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Stopping<Result<Typed, Typed>> {
    let Some(mut writing) = take(check) else {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(Err(typed));
    };
    let bound = bind(check, &mut writing, (node, began, None), typed, false);
    put(check.tokens, writing);
    let local = bound?;
    stand_at(check.checker, at_node(node));
    Ok(Ok(check.typing().variable(Fresh::NEW, local)?))
}

/// Binds in front of the statement in work a statement written `ghost`
/// whose value `value` walks in the position of its name, where nothing
/// is counted, by the rule of a binding as the source writes one: an
/// operator in tracked code, the call of the instance's operation in an
/// erased position (`language/values.md`, Where an operator stands,
/// Hoisting). The answer is the name. Where no sequence stands to take
/// the statement, `value` is not walked, and comes back. O(1) beside
/// `value`.
pub fn bound_ghost<'s, L, W>(check: &mut L, node: Node, value: W) -> Stopping<Result<Typed, W>>
where
    L: crate::view::HoldsTokens<'s>,
    W: FnOnce(&mut L) -> Stopping<Typed>,
{
    match named_ghost(check, node, value)? {
        InFront::Written(local) => Ok(Ok(check.tokens().typing().variable(Fresh::NEW, local)?)),
        InFront::NoneStands(value) => Ok(Err(value)),
    }
}

/// As `bound_ghost`, the answer the local bound, used nowhere yet: a
/// proof a cast then reads by its name (`proof_casts.rs`, `named_proofs`).
// tidy(decides write_in_front): an operator in tracked code, the call of its operation the value of
// a statement written `ghost` in front, walked where the statement in work began; and the proof a
// cast reads, written out, bound so before the cast's statement begins
pub(crate) fn named_ghost<'s, L, W>(
    check: &mut L,
    node: Node,
    value: W,
) -> Stopping<InFront<Local, W>>
where
    L: crate::view::HoldsTokens<'s>,
    W: FnOnce(&mut L) -> Stopping<Typed>,
{
    let text = luminus_checker_report::written::as_written(check.checker().here.statement(), node);
    let written = with_sequence(check, value, |check, writing, value| {
        let statement = writing.statement.clone();
        write_in_front(check, statement, value, |check, value| {
            writing.reserve(&mut check.tokens(), 1);
            let declaring =
                check
                    .tokens()
                    .typing()
                    .bind_type(Fresh::NEW, Some(Class::Ghost), false);
            let binding = declaring.answer(&mut check.tokens().typing(), None)?;
            let value = value(check)?;
            let valued = binding.answer(&mut check.tokens().typing(), value)?;
            let valued = luminus_checker_asking::unify::next(&mut check.asking(), valued)?;
            Ok::<_, Stop>(valued.bound(
                &mut check.tokens().typing(),
                &mut writing.sequence,
                None,
            )?)
        })
    });
    let local = match written {
        InFront::Written(bound) => bound?,
        InFront::NoneStands(value) => return Ok(InFront::NoneStands(value)),
    };
    let check = &mut check.tokens();
    check.checker.scope.enter(None, local);
    check.checker.scope.write_as(local, text);
    decided_late(&mut check.asking(), local)?;
    stand_at(check.checker, at_node(node));
    Ok(InFront::Written(local))
}

/// Adds the statement that binds a part to a sequence, by its rule, as a
/// constant where it is one. The answer is the local of the name.
pub fn bind<'s>(
    check: &mut Tokens<'_, 's>,
    writing: &mut Writing<'s>,
    (node, began, name): (Node, Began, Option<&'s str>),
    typed: Typed,
    constant: bool,
) -> Stopping<luminus_rules::Local> {
    let text = luminus_checker_report::written::as_written(check.checker.here.statement(), node);
    bind_as(check, writing, (text, began, name), typed, constant)
}

/// As `bind`, the part named in messages by `text`.
// tidy(decides write_in_front): a part walked for the statement in work, bound in front of it from
// where it began
fn bind_as<'s>(
    check: &mut Tokens<'_, 's>,
    writing: &mut Writing<'s>,
    (text, began, name): (String, Began, Option<&'s str>),
    typed: Typed,
    constant: bool,
) -> Stopping<luminus_rules::Local> {
    writing.reserve(check, 1);
    let sequence = &mut writing.sequence;
    let binding = write_in_front(check, writing.statement.clone(), typed, |check, typed| {
        check
            .checker
            .rules
            .writing()
            .bind_in_front(sequence, (typed, began), Some(&text), constant)
    })?;
    // Entered once, under the name it has from here on.
    check.checker.scope.enter(name, binding);
    let local = binding;
    // A message names a part bound with no name as it is written.
    if name.is_none() {
        check.checker.scope.write_as(local, text);
    }
    decided_late(&mut check.asking(), binding)?;
    Ok(local)
}

/// Sets aside the value of a binding whose call leans on members not
/// decided yet, until the end of the block decides them
/// (`Check::decide_late`): a rule that needs the value waits for it.
pub fn decided_late(check: &mut Asking<'_, '_>, binding: luminus_rules::Local) -> Stopping<()> {
    if let Some(late) = check.checker.rules.writing().decide_late(binding)? {
        luminus_checker_state::checker::unknowns(check.checker)
            .entry_mut(late.unknown())
            .role = luminus_checker_state::unknowns::Purpose::Late;
        check.asking.decided_late(late);
    }
    Ok(())
}

/// A statement reserved in front of the statement in work, for a part
/// whose walk waits and that is written once it is taken up
/// (`waiting.rs`, `reserve_place`): `placeholder` is the unknown that
/// stands for the part, of the scope where it stands; the statement is
/// bound to it now. Its name, the local it binds, used nowhere yet. None
/// where nothing runs or no sequence stands to take the statement.
// tidy(decides write_in_front): a statement reserved for a part whose walk waits, which hands in
// the unknown that stands for the part
pub(crate) fn reserved_local(
    check: &mut Tokens<'_, '_>,
    (text, node): (String, Option<Node>),
    began: Began,
    placeholder: &Typed,
) -> Stopping<Option<(luminus_rules::Local, Reservation)>> {
    if check.checker.rules.count_kept().position_here().in_type() && !erased_statement_here(check) {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(None);
    }
    let Some(mut writing) = take(check) else {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(None);
    };
    writing.reserve(check, 1);
    let sequence = &mut writing.sequence;
    let made = write_in_front(
        check,
        writing.statement.clone(),
        placeholder,
        |check, placeholder| {
            check
                .checker
                .rules
                .writing()
                .reserve(sequence, placeholder, began, Some(&text))
        },
    );
    let serial = writing.serial;
    put(check.tokens, writing);
    let (binding, reserved) = made?;
    check
        .tokens
        .reservations_open
        .insert(reserved.unknown(), serial);
    check.checker.scope.enter(None, binding);
    let local = binding;
    if let Some(node) = node {
        stand_at(check.checker, at_node(node));
    }
    Ok(Some((local, Reservation { reserved, serial })))
}

/// The environment the walk reads the scope around through: the
/// innermost, where the innermost lambda open is its own and it is not
/// closed.
pub fn in_force(check: &Tokens<'_, '_>) -> Option<usize> {
    let (at, in_work) = check.tokens.frames.innermost::<EnvironmentInWork>()?;
    (in_work.lambdas == check.checker.rules.count_kept().lambdas_open() && !in_work.closed)
        .then_some(at)
}

/// Whether the search offers a token of the scope around the innermost
/// lambda: only through an environment, and not where a name reserved
/// for it stands in the scope, which the search finds as it is.
pub(crate) fn offers(check: &Tokens<'_, '_>, local: Local, path: &[u32]) -> bool {
    in_force(check).is_some() && reserved_here(check, local, path).is_none()
}

/// The name reserved for a token of the scope around that stands where
/// the walk is.
fn reserved_here(check: &Tokens<'_, '_>, local: Local, path: &[u32]) -> Option<Local> {
    let at = in_force(check)?;
    let first = check.tokens.frames.get::<EnvironmentInWork>(at).first;
    let scope = &check.checker.scope.entries();
    check.tokens.logs.environments[first..]
        .iter()
        .rev()
        .filter(|reached| reached.local == local && reached.path == path)
        .filter_map(|reached| reached.reserved)
        .find(|&(name, place)| scope.get(place).is_some_and(|entry| entry.local == name))
        .map(|(name, _)| name)
}

/// A token of the scope around the innermost lambda as a part, where an
/// environment reads it: the name reserved for it where one stands, or a
/// new one. None where no environment is in force, or the local is no
/// token of the scope around.
pub fn through(
    check: &mut Tokens<'_, '_>,
    local: Local,
    path: &[u32],
    type_: Value,
) -> Stopping<Option<Typed>> {
    if !check.checker.rules.count_kept().made_outside_lambda(local) {
        return Ok(None);
    }
    let Some(at) = in_force(check) else {
        return Ok(None);
    };
    if let Some(name) = reserved_here(check, local, path) {
        return Ok(Some(
            check.typing().variable(luminus_rules::Fresh::NEW, name)?,
        ));
    }
    let (node, binder, kept, first) = {
        let in_work = check.tokens.frames.get::<EnvironmentInWork>(at);
        (in_work.node, in_work.binder, in_work.kept, in_work.first)
    };
    // The field of the token: its place among the tokens reached so far,
    // in the order of their first use.
    let mut fields: Vec<(Local, &[u32])> = Vec::new();
    for reached in &check.tokens.logs.environments[first..] {
        if !fields
            .iter()
            .any(|&(other, other_path)| other == reached.local && other_path == reached.path)
        {
            fields.push((reached.local, &reached.path));
        }
    }
    let field = fields
        .iter()
        .position(|&(other, other_path)| other == local && other_path == path)
        .unwrap_or(fields.len()) as u32;
    let text = written_name(check.checker, local, path);
    let depth = check.checker.scope.entries().len();
    let step = crate::waits::waiting::TokensStep::Kept {
        binder,
        field,
        text,
    };
    let expected = check.typing().as_type(type_)?;
    let typed = crate::waits::waiting::postpone(
        check,
        step,
        Some(expected),
        kept,
        luminus_checker_state::checker::node(node),
    )?;
    // The first name of the place kept for it stands in the scope, where
    // the walk stands in a sequence.
    let reserved = match check
        .typing()
        .value(&typed)?
        .as_it_stands_or_fault()?
        .local()
    {
        Some(name) => (depth..check.checker.scope.entries().len())
            .find(|&place| check.checker.scope.entries()[place].local == name)
            .map(|place| (name, place)),
        None => None,
    };
    check.tokens.logs.environments.push(Reached {
        kept,
        local,
        path: path.to_vec(),
        type_,
        reserved,
    });
    Ok(Some(typed))
}

/// How a message names a token read through the environment: its name and
/// the fields read of it.
fn written_name(check: &Checker<'_>, local: Local, path: &[u32]) -> String {
    let mut text = check.scope.named_local(local).to_owned();
    for field in path {
        text.push('.');
        text.push_str(&field.to_string());
    }
    text
}

/// The constructor a value of a type is of, told by the type alone: the
/// one it has, or the one its indices leave that can be built
/// (`Check::alone`). It reads the indices where it stands
/// (`heads::where_it_stands`), and waits on what it cannot read.
// tidy(decides check_alone): the one reader of the constructor a type leaves where a step stands
pub(crate) fn alone(
    check: &mut Tokens<'_, '_>,
    type_: Value,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    match luminus_checker_asking::heads::refusing_where_it_stands(check, |check| {
        check.checker.rules.converting().alone(type_)
    })? {
        Ok(alone) => Ok(alone),
        Err(refused) => Err(refused.into()),
    }
}

/// The statements of a block being written as one sequence, and the frame
/// of the rules' sequence its names fill.
pub struct Writing<'s> {
    pub sequence: luminus_rules::InAttempt<Sequence>,
    /// The names the statement in work bound, to refuse one bound twice.
    pub in_statement: Vec<&'s str>,
    /// What the parts bound in front of its statements hold: where one
    /// gives a new value, or leans on a member not decided yet, the
    /// sequence does, to whatever it stands in.
    /// Where the statement in work began: what is bound in front of it
    /// stands there (`Check::in_front`).
    pub statement: luminus_rules::StatementDepth,
    /// Which sequence of the definition it is: a statement reserved in
    /// front in it is settled once its part is walked (`front::settle`).
    serial: u32,
    /// How deep the scope was where it began.
    pub depth: usize,
    /// The part in work the block of the sequence ends, where it ends
    /// one (`luminus_checker`, `writes.rs`, `hand_on`).
    pub ends: Option<usize>,
    /// Whether a block with no statement of its own stands in the
    /// statement in work: its value is a part of that statement, and a
    /// name given to it is bound in front of it, not after it.
    pub lent: bool,
}

impl<'s> Writing<'s> {
    /// A sequence of `names` names or more, of the type expected of it
    /// where one is.
    pub fn new(check: &mut Tokens<'_, 's>, names: usize, expected: Option<Expected>) -> Self {
        let serial = check.tokens.sequences_ended.len() as u32;
        check.tokens.sequences_ended.push(false);
        Self {
            sequence: check.typing().sequence(Fresh::NEW, expected, names.max(1)),
            in_statement: Vec::new(),
            statement: check.checker.rules.counting().statement_depth(),
            serial,
            depth: check.checker.scope.entries().len(),
            lent: false,
            ends: None,
        }
    }

    /// Makes room for `names` more names: where the frame has none left,
    /// a frame twice as large goes on inside it.
    pub fn reserve(&mut self, check: &mut Tokens<'_, 's>, names: usize) {
        check.typing().room(&mut self.sequence, names);
    }

    /// A statement that binds a value written back to a name of the
    /// scope, which it hides from here on: where a branch learns that a
    /// variable is a value and the term cannot say so, the name of the
    /// variable is bound to the value.
    pub fn bind_in_place_of(
        &mut self,
        check: &mut Tokens<'_, 's>,
        value: Value,
        type_: Value,
        written: &'s str,
        mark: Option<Class>,
    ) -> Stopping<()> {
        let binding = self.bound(
            check,
            |check| {
                let of = check.checker.rules.writing().written_typed(type_)?;
                let asked = check.typing().as_expected(&of)?;
                Ok(luminus_checker_asking::unify::written_back(
                    &mut check.asking(),
                    value,
                    asked,
                )?)
            },
            type_,
            mark,
            Some(written),
        )?;
        check.checker.scope.enter(Some(written), binding);
        Ok(())
    }

    /// The statement that binds what `value` makes where the statement
    /// stands, of a type, held as a mark says, and the binding the rule
    /// gives it.
    fn bound<L: crate::view::HoldsTokens<'s>>(
        &mut self,
        check: &mut L,
        value: impl FnOnce(&mut L) -> Stopping<Typed>,
        type_: Value,
        mark: Option<Class>,
        written: Option<&'s str>,
    ) -> Stopping<luminus_rules::Local> {
        self.reserve(&mut check.tokens(), 1);
        let declaring = check.tokens().typing().bind_type(Fresh::NEW, mark, false);
        // A type that still waits is the value's own, which a name of it
        // takes from the value, as a binding by a name does.
        let written_type = match check.checker().rules.converting().waits_on(type_)? {
            Some(_) => None,
            None => Some(check.checker().rules.writing().written_typed(type_)?),
        };
        let binding = declaring.answer(&mut check.tokens().typing(), written_type)?;
        let value = value(check)?;
        let valued = binding.answer(&mut check.tokens().typing(), value)?;
        let valued = luminus_checker_asking::unify::next(&mut check.asking(), valued)?;
        let name = written.map(|written| check.checker().rules.name(written));
        Ok(valued.bound(&mut check.tokens().typing(), &mut self.sequence, name)?)
    }

    /// The text of a name a pattern binds, refused where the pattern binds
    /// it twice.
    pub fn written(
        &mut self,
        check: &mut Tokens<'_, 's>,
        name: Option<Name>,
    ) -> Stopping<Option<&'s str>> {
        let written = name.map(|name| check.checker.here.statement().text(name));
        if let (Some(name), Some(written)) = (name, written) {
            if self.in_statement.contains(&written) {
                return Err(check.checker.error_found_by(
                    Code::NameDefinedTwice,
                    "syntax.md#match",
                    at_name(name),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", text(written)),
                ));
            }
            self.in_statement.push(written);
        }
        Ok(written)
    }

    /// Brings into scope a name the rule of a statement bound, whose
    /// binder the rule opened. The answer is the level of the binder, by
    /// which it is mentioned.
    pub fn entered(
        &mut self,
        check: &mut Tokens<'_, 's>,
        written: Option<&'s str>,
        binding: luminus_rules::Local,
    ) -> u32 {
        let level = check.checker.scope.entries().len() as u32;
        check.checker.scope.enter(written, binding);
        level
    }

    /// Enters a binding of the sequence that stands for a local handed
    /// on (`luminus_checker`, `loops.rs`, `Handed`).
    pub fn entered_standing_for(
        &mut self,
        check: &mut Tokens<'_, 's>,
        written: Option<&'s str>,
        binding: luminus_rules::Local,
        origin: luminus_rules::Local,
    ) {
        check
            .checker
            .scope
            .enter_standing_for(written, binding, None, origin);
    }

    /// The sequence of the statements over a result, and the scope as it
    /// was at `depth`.
    pub fn finish(
        self,
        check: &mut Tokens<'_, 's>,
        depth: usize,
        result: Typed,
    ) -> Stopping<Typed> {
        // A part bound in front was counted as bound for the statement
        // it stood in. The statement that names it is of this sequence,
        // which the rules read as they read any statement whose value
        // is a new one: what holds a new value gives one, and what
        // leans on a member not decided yet leans on it too.
        let mut sequence = self.sequence;
        check.tokens.sequences_ended[self.serial as usize] = true;
        let serial = self.serial;
        // What was held late of this sequence: the log keeps it, since a
        // sequence may end inside an attempt, which only takes the log
        // back to its mark.
        let gave: Vec<luminus_rules::WalkHeld> = check
            .tokens
            .logs
            .held_late
            .iter()
            .filter(|(of, _)| *of == serial)
            .map(|(_, walk)| walk.clone())
            .collect();
        // A statement reserved in it whose part is not walked yet is a
        // call whose verdict is not known: the sequence leans on it.
        let reserved: Vec<luminus_rules::terms::Unknown> = check
            .tokens
            .reservations_open
            .iter()
            .filter(|(_, of)| **of == serial)
            .map(|(&unknown, _)| unknown)
            .collect();
        for walk in &gave {
            sequence.holds_walk(&mut check.typing(), walk);
        }
        for unknown in reserved {
            sequence.leans_on(
                &mut check.typing(),
                luminus_rules::Leaned::Reserved(unknown),
            );
        }
        let ended = check
            .typing()
            .sequence_ends(Fresh::NEW, sequence, result)
            .map_err(Stop::from)
            .and_then(|ended| luminus_checker_asking::unify::next(&mut check.asking(), ended));
        check.checker.scope.leave(depth);
        ended
    }

    /// Starts a new statement: a name may be bound once in each.
    pub fn new_statement(&mut self) {
        self.in_statement.clear();
    }
}

/// A lambda whose environment is in work: its node, the binder its body
/// reads the tokens of the scope around through, the unknown that binder
/// is of, how many lambdas were open in its body, where its reaches
/// begin in the log, and whether its type is solved.
pub struct EnvironmentInWork {
    pub node: luminus_abstract_syntax::Node,
    pub binder: Local,
    pub kept: Unknown,
    pub lambdas: usize,
    pub first: usize,
    pub closed: bool,
}

/// A token of the scope around read through an environment: the
/// unknown of the environment, the token, its type, and the name
/// reserved for it with the place of that name in the scope.
#[derive(Clone)]
pub struct Reached {
    pub kept: Unknown,
    pub local: Local,
    pub path: Vec<u32>,
    pub type_: Value,
    reserved: Option<(Local, usize)>,
}

/// Where a part that gives a new value is bound.
pub enum Front<'s> {
    /// A sequence being written.
    Writing(Writing<'s>),
    /// The body of a function or of a branch, which has bound no name
    /// yet, the type expected of it, where it began, the part in work
    /// whose end it is (`luminus_checker`, `writes.rs`, `hand_on`), and whether it is lent to
    /// a block with no statement of its own (`Writing::lent`).
    Body(Expected, StatementDepth, Option<usize>, bool),
    /// Nothing is bound here: the sequence is in the hands of the
    /// statement that is being added to it, or the part is one whose walk
    /// was taken up late.
    Closed,
}

/// A statement reserved in front, and the sequence it was reserved in.
pub struct Reservation {
    pub reserved: luminus_rules::Reserved,
    pub serial: u32,
}

/// A statement of a block whose value is walked, by a number of its own
/// (`luminus_checker`, `walk/root.rs`, `statements_made`).
pub struct OpenStatement(pub u32);
