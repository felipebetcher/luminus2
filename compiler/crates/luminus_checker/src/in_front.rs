//! Writing in front of the statement in work (`front.rs`, where the
//! account is): a statement bound in front (`write_in_front`, `bind`,
//! `bound_local`, `bound`), one reserved for a part that waits
//! (`reserved`, `reserved_local`), a local opened into names (`opened`,
//! `opened_local`, `taken_apart`), the front a body is (`body`, `take`,
//! `put`), and the names of the environment of a lambda reserved in
//! front (`in_force`, `through`; `environment.rs`).
//!
//! Time: O(1) for each statement written, beside its type written back.

use crate::checked::stand_at;
use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::environment::{EnvironmentInWork, Reached};
use crate::front::{Front, Reservation};
use crate::statements::Writing;
use crate::walk::Step;
use luminus_rules::{
    Began, Expected, Fresh, Local, Refusal, RestStep, SplitStep, Standing, StatementDepth, Typed,
    Value,
};
use luminus_syntax::{Node, Statement};

/// Walks the body of a function or of a branch as a front: where a part
/// of it is bound in front, the body is the sequence of those names over
/// its value. `ends` is the part in work the body ends, where it ends
/// one.
pub(crate) fn body<'s>(
    check: &mut Elaborator<'s>,
    (expected, ends): (Expected, Option<usize>),
    walk: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
) -> Elab<Typed> {
    let run = &mut check.elaboration;
    let depth = run.scope.len();
    let begun = check.statement_depth();
    let run = &mut check.elaboration;
    run.context.push(Front::Body(expected, begun, ends, false));
    let walked = walk(check);
    let front = check.elaboration.context.pop::<Front>();
    let typed = walked?;
    match front {
        Front::Writing(writing) => writing.finish(check, depth, typed),
        _ => Ok(typed),
    }
}

/// Writes a statement in front of the statement in work, which began at
/// `depth` (`Check::in_front`), by `write`, given `part`. O(1) beside
/// `write`.
pub(crate) fn write_in_front<'s, P, T>(
    check: &mut Elaborator<'s>,
    depth: StatementDepth,
    part: P,
    write: impl FnOnce(&mut Elaborator<'s>, P) -> T,
) -> T {
    luminus_rules::Typing::in_front(check, depth, |check| write(check, part))
}

/// Takes the sequence of the innermost front, to add a statement to it.
/// The front is closed until `put` gives the sequence back.
/// Whether a part walked where nothing runs may be bound in front of the
/// statement in work of the innermost front: one where nothing runs, the
/// part in no type of it (`Check::erased_in_front_of`).
pub(crate) fn erased_statement_here(check: &Elaborator<'_>) -> bool {
    let depth = match check.elaboration.context.last::<Front>() {
        Some(Front::Writing(writing)) => writing.statement,
        Some(Front::Body(_, begun, _, _)) => *begun,
        Some(Front::Closed) | None => return false,
    };
    check.erased_in_front_of(depth)
}

pub(crate) fn take<'s>(check: &mut Elaborator<'s>) -> Option<Writing<'s>> {
    let front = check.elaboration.context.last_mut::<Front>()?;
    match std::mem::replace(front, Front::Closed) {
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

pub(crate) fn put<'s>(check: &mut Elaborator<'s>, writing: Writing<'s>) {
    if let Some(front) = check.elaboration.context.last_mut::<Front>() {
        *front = Front::Writing(writing);
    }
}

/// Binds a part in front of the statement in work whatever its verdict,
/// as a new value where it gives one, and answers its name: a part the
/// statement then opens by its name. None where no sequence stands to
/// take the statement.
pub(crate) fn bound_local(
    check: &mut Elaborator<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Elab<Option<luminus_rules::Local>> {
    let Some(mut writing) = take(check) else {
        check.began_unused(began)?;
        return Ok(None);
    };
    let bound = bind(check, &mut writing, (node, began, None), typed, false);
    put(check, writing);
    let local = bound?;
    stand_at(check, at_node(node));
    Ok(Some(local))
}

/// Where the statement in work began, in the innermost front that takes
/// a statement; none where none does.
pub(crate) fn statement_began(check: &Elaborator<'_>) -> Option<StatementDepth> {
    match check.elaboration.context.last::<Front>()? {
        Front::Writing(writing) => Some(writing.statement),
        Front::Body(_, begun, _, _) => Some(*begun),
        Front::Closed => None,
    }
}

/// A part bound in front of the statement in work and opened there into
/// `count` names with none written, or bound as one name where `count`
/// is 1 and it gives no tuple: what a call gives back comes into scope,
/// where the search for tokens finds it. None where no sequence stands to
/// take the statement.
pub(crate) fn opened(
    check: &mut Elaborator<'_>,
    node: Node,
    began: Began,
    typed: Typed,
    count: usize,
) -> Elab<Option<Vec<luminus_rules::Local>>> {
    let tuple = matches!(check.weak_head(typed.type_())?, Value::TupleType(_));
    let Some(local) = bound_local(check, node, began, typed)? else {
        return Ok(None);
    };
    if !tuple {
        return Ok(Some(vec![local]));
    }
    opened_names(check, node, local, count)
}

/// A local of a tuple type, bound in front of the statement in work,
/// opened there into `count` names with none written (`opened_local`),
/// the walk standing at `node` again after: the names, none where no
/// sequence stands to take the statement.
pub(crate) fn opened_names(
    check: &mut Elaborator<'_>,
    node: Node,
    local: luminus_rules::Local,
    count: usize,
) -> Elab<Option<Vec<luminus_rules::Local>>> {
    let Some(bindings) = opened_local(check, local, count)? else {
        return Ok(None);
    };
    stand_at(check, at_node(node));
    let mut locals = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let Value::Local(local) = binding else {
            return Err(luminus_rules::Wrong::Malformed.into());
        };
        locals.push(local);
    }
    Ok(Some(locals))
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
pub(crate) fn opened_local(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
    count: usize,
) -> Elab<Option<Vec<Value>>> {
    if matches!(check.standing(), Standing::Erased) && !erased_statement_here(check) {
        return Ok(None);
    }
    let Some(mut writing) = take(check) else {
        return Ok(None);
    };
    writing.reserve(check, count);
    let mut bindings = Vec::with_capacity(count);
    let statement = writing.statement;
    let outcome = write_in_front(check, statement, (), |check, ()| {
        let subject = check.subject();
        let whole = check.variable(Fresh::NEW, local)?;
        bindings =
            check.open_statement(&mut writing.sequence, whole, &subject, &vec![None; count])?;
        Ok::<_, Stop>(())
    });
    for binding in &bindings {
        writing.entered(check, None, *binding);
    }
    put(check, writing);
    outcome?;
    Ok(Some(bindings))
}

/// Takes apart, in front of the statement in work, a local of a `type`
/// by the constructor of that number, the one its type leaves: an
/// equation the checker was given, as the `same` of a read, so that what
/// its unification learns, the value read being the content, holds to
/// the end of the sequence (`language/memory.md`, A cell and its
/// content), or a `tracked` value the search opens (`tokens/`). Nothing
/// where no sequence with a type stands to take the statement, since only
/// a sequence of a known type holds one. The answer says whether it was.
pub(crate) fn taken_apart(
    check: &mut Elaborator<'_>,
    node: Node,
    proof: luminus_rules::Local,
    constructor: u32,
) -> Elab<bool> {
    // The statement unifies the indices of the proof's type with the
    // constructor's where it stands, and cannot wait: what that reads of
    // a part of a loop's head is kept first, by the same unification run
    // as a probe, which writes nothing (`heads::refusing_where_it_stands`).
    // A refusal is the rule's to say.
    let type_ = check.local_type(proof);
    let environment = check.writer().environment_now();
    let probed = crate::heads::where_it_stands(check, |check| {
        let asked = (type_, Value::Local(proof), constructor, environment);
        match luminus_rules::Typing::probing(check, asked, |_, _| ()) {
            Ok(_) | Err(Refusal::Wrong(_) | Refusal::Differs(..)) => {}
            Err(stuck @ Refusal::Stuck(_)) => return Err(stuck.into()),
        }
        Ok(())
    });
    match probed {
        Ok(()) | Err(Stop::Refusal(Refusal::Stuck(_))) => {}
        Err(stop) => return Err(stop),
    }
    let Some(mut writing) = take(check) else {
        return Ok(false);
    };
    if writing.sequence.expected().is_none() {
        put(check, writing);
        return Ok(false);
    }
    let mut bindings = Vec::new();
    let statement = writing.statement;
    let outcome = write_in_front(check, statement, (), |check, ()| {
        // It takes the proof apart here, so it reads the indices of its type
        // where it stands (`alone`).
        crate::in_front::alone(check, check.local_type(proof))?;
        let subject = check.subject();
        let whole = check.variable(Fresh::NEW, proof)?;
        let sequence = &mut writing.sequence;
        let asking =
            check.take_statement(sequence, whole, subject, constructor, Vec::new(), false)?;
        let stated = check.written_typed(asking.expected())?;
        let stated = asking.answer(check, stated)?;
        let step = crate::unify::next(check, stated)?;
        // It has no other branch: the type leaves one constructor.
        let SplitStep::Ends(rest) = step else {
            return Err(luminus_rules::Wrong::Malformed.into());
        };
        let mut step = rest.bind(check, sequence, Vec::new())?;
        loop {
            step = match step {
                RestStep::AsksHypothesis(asking) => {
                    let stated = crate::motives::stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, sequence, stated)?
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
    put(check, writing);
    outcome?;
    Ok(true)
}

/// Binds a part in front of the statement in work whatever it gives,
/// and answers its name: an operator of the machine is bound so, and its
/// equation is then a field of a name in scope
/// (`language/values.md`, Hoisting). None where no sequence stands to
/// take the statement.
pub(crate) fn bound(
    check: &mut Elaborator<'_>,
    node: Node,
    began: Began,
    typed: Typed,
) -> Elab<Result<Typed, Typed>> {
    let Some(mut writing) = take(check) else {
        check.began_unused(began)?;
        return Ok(Err(typed));
    };
    let bound = bind(check, &mut writing, (node, began, None), typed, false);
    put(check, writing);
    let local = bound?;
    stand_at(check, at_node(node));
    Ok(Ok(check.variable(Fresh::NEW, local)?))
}

/// Adds the statement that binds a part to a sequence, by its rule, as a
/// constant where it is one. The answer is the local of the name.
pub(crate) fn bind<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut Writing<'s>,
    (node, began, name): (Node, Began, Option<&'s str>),
    typed: Typed,
    constant: bool,
) -> Elab<luminus_rules::Local> {
    writing.reserve(check, 1);
    let text = as_written(check.elaboration.statement, node);
    let sequence = &mut writing.sequence;
    let binding = write_in_front(check, writing.statement, typed, |check, typed| {
        check.bind_in_front(sequence, (typed, began), Some(&text), constant)
    })?;
    // Entered once, under the name it has from here on.
    check.elaboration.enter(name, binding);
    let Value::Local(local) = binding else {
        return Err(Stop::from(luminus_rules::Wrong::Malformed));
    };
    // A message names a part bound with no name as it is written.
    if name.is_none() {
        check.elaboration.logs.as_written.insert(local, text);
    }
    decided_late(check, binding)?;
    Ok(local)
}

/// Sets aside the value of a binding whose call leans on members not
/// decided yet, until the end of the block decides them
/// (`Check::decide_late`): a rule that needs the value waits for it.
pub(crate) fn decided_late(check: &mut Elaborator<'_>, binding: Value) -> Elab<()> {
    if let Some(late) = check.decide_late(binding)? {
        crate::elaboration::unknowns(check)
            .entry_mut(late.unknown())
            .role = crate::unknowns::Purpose::Late;
        check.elaboration.logs.late.push(late);
    }
    Ok(())
}

/// A statement reserved in front of the statement in work, for a part
/// whose walk waits on an unknown and that may give a new value once it
/// is walked: a call or a `match` (`walk.rs`). `placeholder` is the
/// unknown that stands for the part, of the scope where it stands; the
/// statement is bound to it now, and the part is the name of the
/// statement. None where nothing runs or no sequence stands to take the
/// statement: the part then stays where it is.
pub(crate) fn reserved(
    check: &mut Elaborator<'_>,
    (text, node): (String, Option<Node>),
    began: Began,
    placeholder: &Typed,
) -> Elab<Option<(Typed, Reservation)>> {
    let Some((local, reservation)) = reserved_local(check, (text, node), began, placeholder)?
    else {
        return Ok(None);
    };
    let name = check.variable(Fresh::NEW, local)?;
    Ok(Some((name, reservation)))
}

/// A statement reserved in front, as `reserved`, with its name: the
/// local it binds, used nowhere yet.
pub(crate) fn reserved_local(
    check: &mut Elaborator<'_>,
    (text, node): (String, Option<Node>),
    began: Began,
    placeholder: &Typed,
) -> Elab<Option<(luminus_rules::Local, Reservation)>> {
    if matches!(check.standing(), Standing::Erased) {
        check.began_unused(began)?;
        return Ok(None);
    }
    let Some(mut writing) = take(check) else {
        check.began_unused(began)?;
        return Ok(None);
    };
    writing.reserve(check, 1);
    let sequence = &mut writing.sequence;
    let made = write_in_front(
        check,
        writing.statement,
        placeholder,
        |check, placeholder| check.reserve(sequence, placeholder, began, Some(&text)),
    );
    let serial = writing.serial;
    put(check, writing);
    let (binding, reserved) = made?;
    check
        .elaboration
        .reservations_open
        .push((serial, reserved.unknown()));
    check.elaboration.enter(None, binding);
    let Value::Local(local) = binding else {
        return Err(Stop::from(luminus_rules::Wrong::Malformed));
    };
    if let Some(node) = node {
        stand_at(check, at_node(node));
    }
    Ok(Some((local, Reservation { reserved, serial })))
}

/// A part of the source as its name is written: its tokens with one space
/// where the source has any, none after `(` or `[` nor before `)`, `]` or
/// `,`, and no `,` before a closing bracket (`language/syntax.md`,
/// Blocks). The program cannot write the name, since it is no identifier.
/// O(the tokens).
pub(crate) fn as_written(statement: Statement<'_>, node: Node) -> String {
    let tokens: Vec<_> = statement.tokens(node).collect();
    let mut text = String::new();
    let mut before: Option<(&str, u32)> = None;
    for (at, &token) in tokens.iter().enumerate() {
        let written = statement.token_text(token);
        let closes = matches!(written, ")" | "]");
        if written == ","
            && tokens
                .get(at + 1)
                .is_some_and(|next| matches!(statement.token_text(*next), ")" | "]"))
        {
            continue;
        }
        let bytes = statement.token_bytes(token);
        if let Some((last, end)) = before
            && end < bytes.start
            && !matches!(last, "(" | "[")
            && !closes
            && written != ","
        {
            text.push(' ');
        }
        text.push_str(written);
        before = Some((written, bytes.end));
    }
    text
}

/// The environment the walk reads the scope around through: the
/// innermost, where the innermost lambda open is its own and it is not
/// closed.
pub(crate) fn in_force(check: &Elaborator<'_>) -> Option<usize> {
    let (at, in_work) = check.elaboration.context.innermost::<EnvironmentInWork>()?;
    (in_work.lambdas == check.lambdas_open() && !in_work.closed).then_some(at)
}

/// Whether the search offers a token of the scope around the innermost
/// lambda: only through an environment, and not where a name reserved
/// for it stands in the scope, which the search finds as it is.
pub(crate) fn offers(check: &Elaborator<'_>, local: Local, path: &[u32]) -> bool {
    in_force(check).is_some() && reserved_here(check, local, path).is_none()
}

/// The name reserved for a token of the scope around that stands where
/// the walk is.
pub(crate) fn reserved_here(check: &Elaborator<'_>, local: Local, path: &[u32]) -> Option<Local> {
    let at = in_force(check)?;
    let first = check.elaboration.context.get::<EnvironmentInWork>(at).first;
    let scope = &check.elaboration.scope;
    check.elaboration.logs.environments[first..]
        .iter()
        .rev()
        .filter(|reached| reached.local == local && reached.path == path)
        .filter_map(|reached| reached.reserved)
        .find(|&(name, place)| {
            scope
                .get(place)
                .is_some_and(|entry| entry.local == Value::Local(name))
        })
        .map(|(name, _)| name)
}

/// A token of the scope around the innermost lambda as a part, where an
/// environment reads it: the name reserved for it where one stands, or a
/// new one. None where no environment is in force, or the local is no
/// token of the scope around.
pub(crate) fn through(
    check: &mut Elaborator<'_>,
    local: Local,
    path: &[u32],
    type_: Value,
) -> Elab<Option<Typed>> {
    if !check.made_outside_lambda(local) {
        return Ok(None);
    }
    let Some(at) = in_force(check) else {
        return Ok(None);
    };
    if let Some(name) = reserved_here(check, local, path) {
        return Ok(Some(check.variable(luminus_rules::Fresh::NEW, name)?));
    }
    let (node, binder, kept, first) = {
        let in_work = check.elaboration.context.get::<EnvironmentInWork>(at);
        (in_work.node, in_work.binder, in_work.kept, in_work.first)
    };
    // The field of the token: its place among the tokens reached so far,
    // in the order of their first use.
    let mut fields: Vec<(Local, &[u32])> = Vec::new();
    for reached in &check.elaboration.logs.environments[first..] {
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
    let text = written_name(check, local, path);
    let depth = check.elaboration.scope.len();
    let step = Step::Kept {
        binder,
        field,
        text,
    };
    let expected = check.as_type(type_)?;
    let typed = crate::tokens::waiting::postpone(
        check,
        step,
        Some(expected),
        kept,
        crate::elaboration::node(node),
    )?;
    // The name reserved stands at the end of the scope, where the walk
    // stands in a sequence.
    let reserved = (check.elaboration.scope.len() == depth + 1)
        .then(|| match check.elaboration.scope[depth].local {
            Value::Local(name) => Some((name, depth)),
            _ => None,
        })
        .flatten();
    check.elaboration.logs.environments.push(Reached {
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
pub(crate) fn written_name(check: &Elaborator<'_>, local: Local, path: &[u32]) -> String {
    let mut text = check.elaboration.named_local(local).to_owned();
    for field in path {
        text.push('.');
        text.push_str(&field.to_string());
    }
    text
}

/// The constructor a value of a type is of, told by the type alone: the
/// one it has, or the one its indices leave that can be built
/// (`Check::alone`). None where it waits. It reads the indices where it
/// stands (`heads::where_it_stands`).
pub(crate) fn alone(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<u32>> {
    match crate::heads::refusing_where_it_stands(check, |check| check.alone(type_))? {
        Ok(alone) => Ok(alone),
        Err(Refusal::Stuck(_)) => Ok(None),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}
