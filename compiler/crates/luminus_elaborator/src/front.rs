//! A part that gives a new value, bound in front of its statement
//! (`language/syntax.md`, Blocks).
//!
//! A call that is no term gives a new value, and what it gives has a name:
//! the kernel's rules refuse one inside a part they look at or give to a
//! binder (`luminus_kernel`, `action.rs`). So where the walk of an
//! argument, of a callee, of the value a field is read of, of a scrutinee
//! or of a value a pattern opens raised one, `named` writes the part as a
//! statement of the sequence around it, in front of the statement in work,
//! and the part is the name of that statement. It asks after the part is
//! walked, where it stands and against the type expected of it, so nothing
//! is walked twice. A block or a `match` that gives a new value is bound
//! the same way, since the rule asks of the part and not of its form.
//!
//! **Where it is bound.** A front is a sequence a name can be added to: a
//! block with statements, and the body of a function or of a branch,
//! which becomes a sequence when its first name is bound. A block with no
//! statement only groups, and has none. Nothing is bound at the top level,
//! where nothing runs, nor from a part whose walk is taken up after other
//! terms were written around where it stood (`walk.rs`).
//!
//! **The terms written before.** The name opens a binder under terms of
//! the statement that are written already, as the arguments before the
//! part. Such a term is raised by the writer where it is used
//! (`luminus_kernel`, `Writing::raise`), which costs O(1) and nothing
//! where no name was bound since the term was written.
//!
//! A new form that walks a part and then gives it to a rule asks `named`
//! after the walk. A new body that is a block of its own is walked inside
//! `body`.
//!
//! **A part that waits.** A call or a `match` whose walk waits on an
//! unknown has its statement reserved in front when it is kept, and is
//! the name of that statement; the walk taken up settles it (`reserved`,
//! `settle`). Where the sequence it stands in ended before, what holds
//! the sequence was written as a term: a new value is then refused as
//! where none was reserved, since the function the sequence is the body
//! of may have been given to a call whose verdict read it.
//!
//! **A member not decided yet.** A call of a member of the cycle in work
//! whose answer is not known is bound the same way, as a binding that
//! keeps the call for its value and the members it leans on: that is a
//! valid term whichever way the members are decided, and the end of the
//! block reads whether a rule opened the value (`actions.rs`).
//!
//! Time: O(1) for each part asked, and for one that is bound its type
//! written back. Space: one statement for each part bound.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{
    Began, Expected, Fresh, Refusal, RestStep, SplitStep, Standing, StatementDepth, Typed, Value,
    Verdict,
};
use luminus_syntax::{Node, Statement};

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::stand_at;
use crate::statements::Writing;

/// Where a part that gives a new value is bound.
pub(crate) enum Front<'s> {
    /// A sequence being written.
    Writing(Writing<'s>),
    /// The body of a function or of a branch, which has bound no name
    /// yet, the type expected of it, where it began, the part in work
    /// whose end it is (`writes.rs`, `hand_on`), and whether it is lent to
    /// a block with no statement of its own (`Writing::lent`).
    Body(Expected, StatementDepth, Option<usize>, bool),
    /// Nothing is bound here: the sequence is in the hands of the
    /// statement that is being added to it, or the part is one whose walk
    /// was taken up late.
    Closed,
}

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

/// Walks a part with no front around it: one whose walk is taken up
/// late.
pub(crate) fn closed<'s, T>(
    check: &mut Elaborator<'s>,
    walk: impl FnOnce(&mut Elaborator<'s>) -> T,
) -> T {
    check.elaboration.context.push(Front::Closed);
    let answer = walk(check);
    check.elaboration.context.pop::<Front>();
    answer
}

/// Writes a statement in front of the statement in work, which began at
/// `depth` (`Check::front_opens`): `write` is the driver's own, between
/// the mark and its close, and the close is owed whatever it answers, so
/// a failure leaves no front open. O(1) beside `write`.
pub(crate) fn write_in_front<'s, P, T>(
    check: &mut Elaborator<'s>,
    depth: StatementDepth,
    part: P,
    write: impl FnOnce(&mut Elaborator<'s>, P) -> T,
) -> T {
    let front = check.front_opens(depth);
    let written = write(check, part);
    check.front_closes(front);
    written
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

/// The term of a part a rule looks at or gives to a binder, walked since
/// it `began`: the part itself where it is a term, and otherwise
/// the name of a statement that binds it in front of the statement in
/// work.
pub(crate) fn named(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    typed: Typed,
) -> Elab<Typed> {
    named_in_front(check, node, began, typed).map(|(typed, _)| typed)
}

/// As `named`, and whether the part was bound in front: its name is then
/// a part of its own, which a rule takes in a subject of its own.
pub(crate) fn named_in_front(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    typed: Typed,
) -> Elab<(Typed, bool)> {
    let mark = began.raised();
    let verdict = check.verdict_since(mark);
    if verdict == Verdict::Term || matches!(check.standing(), Standing::Erased) {
        return Ok((typed, false));
    }
    let members = check.undecided_since(mark).to_vec();
    let top_level = !check.elaboration.context.any::<Front>();
    let Some(mut writing) = take(check) else {
        if verdict == Verdict::Undecided {
            // It stands where it is: refused where a member it leans on
            // is an action.
            let spot = check.elaboration.place(at_node(node)).spot();
            for member in members {
                check.lean(member, spot);
            }
            check.bound_since(mark);
            return Ok((typed, false));
        }
        return Err(if top_level {
            check.elaboration.error_found_by(
                Code::CallIsNoTerm,
                "theory.md#rules",
                at_node(node),
                Message::new(
                    "this gives a new value each time it runs, and nothing runs at the top level: a module hands it out through a function",
                ),
            )
        } else {
            check.elaboration.error_found_by(
                Code::CannotInfer,
                "syntax.md#application",
                at_node(node),
                Message::new(
                    "the type of what is called here was not known when its statement was read, and the call gives a new value: write the type",
                ),
            )
        });
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, None),
        typed,
        (verdict, false),
        &members,
    );
    put(check, writing);
    let local = bound?;
    check.bound_since(mark);
    stand_at(check, at_node(node));
    // The name stands as the part did: apart, where a rule takes it.
    let name = check.walked_apart(|check| check.variable(Fresh::NEW, local))?;
    Ok((name, true))
}

/// Binds a part in front of the statement in work whatever its verdict,
/// as a new value where it gives one, and answers its name: a part the
/// statement then opens by its name. None where no sequence stands to
/// take the statement.
pub(crate) fn bound_local(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    typed: Typed,
) -> Elab<Option<luminus_kernel::Local>> {
    let mark = began.raised();
    let verdict = match check.verdict_since(mark) {
        _ if matches!(check.standing(), Standing::Erased) => Verdict::Term,
        verdict => verdict,
    };
    let members = check.undecided_since(mark).to_vec();
    let Some(mut writing) = take(check) else {
        return Ok(None);
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, None),
        typed,
        (verdict, false),
        &members,
    );
    put(check, writing);
    let local = bound?;
    check.bound_since(mark);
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
    began: &Began,
    typed: Typed,
    count: usize,
) -> Elab<Option<Vec<luminus_kernel::Local>>> {
    let tuple = matches!(check.weak_head(typed.type_())?, Value::TupleType(_));
    let Some(local) = bound_local(check, node, began, typed)? else {
        return Ok(None);
    };
    if !tuple {
        return Ok(Some(vec![local]));
    }
    opened_names(check, node, began, local, count)
}

/// A local of a tuple type, bound in front of the statement in work,
/// opened there into `count` names with none written (`opened_local`),
/// the walk standing at `node` again after: the names, none where no
/// sequence stands to take the statement.
pub(crate) fn opened_names(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    local: luminus_kernel::Local,
    count: usize,
) -> Elab<Option<Vec<luminus_kernel::Local>>> {
    let Some(bindings) = opened_local(check, local, count)? else {
        return Ok(None);
    };
    check.bound_since(began.raised());
    stand_at(check, at_node(node));
    let mut locals = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let Value::Local(local) = binding else {
            return Err(luminus_kernel::Wrong::Malformed.into());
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
    local: luminus_kernel::Local,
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
    proof: luminus_kernel::Local,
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
        match check.probe(type_, Value::Local(proof), constructor, environment) {
            Ok(Some(probe)) => check.unprobe(probe),
            Ok(None) | Err(Refusal::Wrong(_) | Refusal::Differs(..)) => {}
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
        // where it stands (`statements::alone`).
        crate::statements::alone(check, check.local_type(proof))?;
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
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let mut step = rest.bind(check, sequence, Vec::new())?;
        loop {
            step = match step {
                RestStep::AsksHypothesis(asking) => {
                    let stated = crate::rows::stated(check, node, &asking.hypothesis())?;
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

/// Binds a part in front of the statement in work under a name of the
/// source, which stands for it from there, and answers its local: none
/// where no sequence stands to take the statement.
pub(crate) fn bound_named<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    began: &Began,
    typed: Typed,
    name: &'s str,
) -> Elab<Option<luminus_kernel::Local>> {
    let mark = began.raised();
    let verdict = check.verdict_since(mark);
    let members = check.undecided_since(mark).to_vec();
    let Some(mut writing) = take(check) else {
        return Ok(None);
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, Some(name)),
        typed,
        (verdict, false),
        &members,
    );
    put(check, writing);
    let local = bound?;
    check.bound_since(mark);
    stand_at(check, at_node(node));
    Ok(Some(local))
}

/// Binds a part in front of the statement in work whatever it gives,
/// and answers its name: an operator of the machine is bound so, and its
/// equation is then a field of a name in scope
/// (`language/values.md`, Hoisting). None where no sequence stands to
/// take the statement.
pub(crate) fn bound(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    typed: Typed,
) -> Elab<Result<Typed, Typed>> {
    let Some(mut writing) = take(check) else {
        return Ok(Err(typed));
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, None),
        typed,
        (Verdict::Term, false),
        &[],
    );
    put(check, writing);
    let local = bound?;
    stand_at(check, at_node(node));
    Ok(Ok(check.variable(Fresh::NEW, local)?))
}

/// Binds a part the checker computed in front of the statement in work,
/// as a constant (`language/values.md`, Constants and keys), and answers
/// its name; the part itself where no sequence stands to take the
/// statement.
pub(crate) fn constant(
    check: &mut Elaborator<'_>,
    node: Node,
    began: &Began,
    typed: Typed,
) -> Elab<Result<Typed, Typed>> {
    let Some(mut writing) = take(check) else {
        return Ok(Err(typed));
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, None),
        typed,
        (Verdict::Term, true),
        &[],
    );
    put(check, writing);
    let local = bound?;
    stand_at(check, at_node(node));
    Ok(Ok(check.variable(Fresh::NEW, local)?))
}

/// Binds a part the checker computes in front of the statement in work,
/// as a constant entered under `name`, and answers its local: none where
/// no sequence stands to take the statement.
pub(crate) fn bound_constant<'s>(
    check: &mut Elaborator<'s>,
    (node, name): (Node, &'s str),
    began: &Began,
    typed: Typed,
) -> Elab<Option<luminus_kernel::Local>> {
    let Some(mut writing) = take(check) else {
        return Ok(None);
    };
    let bound = bind(
        check,
        &mut writing,
        (node, began, Some(name)),
        typed,
        (Verdict::Term, true),
        &[],
    );
    put(check, writing);
    Ok(Some(bound?))
}

/// Adds the statement that binds a part to a sequence, by its rule, as a
/// constant where it is one. The answer is the local of the name.
fn bind<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut Writing<'s>,
    (node, began, name): (Node, &Began, Option<&'s str>),
    typed: Typed,
    (verdict, constant): (Verdict, bool),
    members: &[Leaned],
) -> Elab<luminus_kernel::Local> {
    writing.reserve(check, 1);
    let text = as_written(check.elaboration.statement, node);
    let sequence = &mut writing.sequence;
    let binding = write_in_front(check, writing.statement, typed, |check, typed| {
        check.bind_in_front(
            sequence,
            (typed, began),
            verdict,
            members,
            Some(&text),
            constant,
        )
    })?;
    // Entered once, under the name it has from here on.
    check.elaboration.enter(name, binding);
    let Value::Local(local) = binding else {
        return Err(Stop::from(luminus_kernel::Wrong::Malformed));
    };
    // A message names a part bound with no name as it is written.
    if name.is_none() {
        check.elaboration.logs.as_written.insert(local, text);
    }
    decided_late(check, binding)?;
    writing.holds.join(verdict, members);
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
    began: &Began,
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
    began: &Began,
    placeholder: &Typed,
) -> Elab<Option<(luminus_kernel::Local, Reservation)>> {
    if matches!(check.standing(), Standing::Erased) {
        return Ok(None);
    }
    let Some(mut writing) = take(check) else {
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
        return Err(Stop::from(luminus_kernel::Wrong::Malformed));
    };
    if let Some(node) = node {
        stand_at(check, at_node(node));
    }
    Ok(Some((local, Reservation { reserved, serial })))
}

/// A statement reserved in front, and the sequence it was reserved in.
pub(crate) struct Reservation {
    reserved: luminus_kernel::Reserved,
    serial: u32,
}

/// Decides what a statement reserved in front binds, once its part was
/// walked, by the verdict of what was typed in it, and keeps that
/// verdict for whatever leaned on the statement (`Leaned::Reserved`).
/// The sequence it stands in holds the verdict when it ends; where it
/// ended first, it leaned on the statement there (`Writing::finish`),
/// and so did each function whose body holds it.
pub(crate) fn settle(
    check: &mut Elaborator<'_>,
    reservation: Reservation,
    (verdict, members): (Verdict, Vec<Leaned>),
) -> Elab<()> {
    let local = reservation.reserved.local();
    let unknown = reservation.reserved.unknown();
    check.settle_reserved(reservation.reserved, verdict, &members)?;
    decided_late(check, Value::Local(local))?;
    let run = &mut check.elaboration;
    run.reservations_open.retain(|(_, open)| *open != unknown);
    if !run.sequences_ended[reservation.serial as usize] && verdict != Verdict::Term {
        run.logs
            .held_late
            .push((reservation.serial, verdict, members.clone()));
    }
    Ok(())
}

/// What a verdict leaned on, for the call that leaned on it.
pub(crate) type Leaned = luminus_kernel::Leaned;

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
