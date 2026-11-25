//! A `loop` and an end of its body (`language/values.md`, `loop`, The
//! translation): a loop is a join point of its written variables
//! (`joins.rs`), bound where the loop stands and called with their
//! current values; its body is read with its ends as ends
//! (`Reading::End`), and an end calls the join point with the values its
//! written variables have there, or leaves the loop with its value. A
//! loop read as a value exits with its value, since nothing after it reads
//! what it writes; one read as an end, the entry of a label among them
//! (`joins.rs`, `labelled`), exits where that end goes.
//!
//! Time: O(the written variables) holes for a loop, beside a walk of its
//! body's nodes to find whether it calls itself; O(the written variables)
//! for an end.

use luminus_checker::{Wrong, value_at};
use luminus_rules::{Acting, Array, Feature, Hole, Refusal, Rules, Within, indices, waits};
use luminus_syntax::{Node, NodeKind, Statement, Token};
use luminus_terms::{Binder, Bound, Default, JoinEnds, Kind, Kinded, Term};

use crate::Elaborating;
use crate::forms::joins::{
    carried_by, current_values, ended, ending, key_at, loop_calls_itself, rebound, written_in,
};
use crate::forms::{At, at, kind_hole, node_kinds, part};
use crate::holes::{Ends, KindOf, Local, Looping, Reading, To, TypeOfHole};

pub struct Loops;
impl Feature for Loops {}

node_kinds!(Loops: LoopForm, EndForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Loops, R>,
) -> Within<'w, Elaborating<'b>, Loops, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<LoopForm, _, _, _>(loop_form)
        .perform_for::<EndForm, _, _, _>(end_form)
}

/// A `loop` (`language/values.md`, `loop`, The translation): a join point of
/// its written variables, bound where the loop stands and called with their
/// current values, to the type of the loop. Read as a value, it exits with
/// its value; read as an end, it exits where the end goes. Its body is read
/// with its ends as ends (`Reading::End`). Each written variable's type is
/// its binding's type hole, read over the other written variables before
/// it. A loop read as a value whose written variables are read after it,
/// which a block binds in front of its statement (`joins.rs`, `labels`),
/// one with invariants, and one that carries a value used once, are
/// counted apart.
#[waits]
pub(crate) fn loop_form<'w, 'b>(
    action: crate::holes::Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let luminus_syntax::Expression::Loop {
        name,
        invariants,
        unbounded,
        body,
    } = at.statement.expression(at.node)
    else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    if invariants.is_some_and(|mut invariants| invariants.next().is_some()) {
        return Err(at.fault(world, Wrong::Unwritten("the invariants of a loop")));
    }
    let Some(value_type) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let around = at.reading.ends().map(|ends| *world.ends.get(ends));
    let found = written_in(at, body, world)?;
    // Each type is mentioned again under a renaming.
    let mut written = Array::new();
    for index in indices(0..found.len()) {
        let (token, level, hole) = found.read(world)[index];
        let hole = crate::holes::renamable(acting, hole, world).await?;
        written = written.with((token, level, hole), world);
    }
    if around.is_none() && read_after(at.statement, at.node, written, world) {
        let wrong = Wrong::Unwritten("a loop whose written variables are read after it");
        return Err(at.fault(world, wrong));
    }
    let written_names = Array::of(written.read(world).iter().map(|&(name, _, _)| name), world);
    if !carried_by(at, (Array::of([body], world), written_names), world)
        .await?
        .is_empty()
    {
        return Err(at.fault(world, Wrong::Unwritten("a value used once a loop carries")));
    }
    let checker = &world.world;
    let growing = checker.growing();
    let outer = world.locals(at.locals).len() as u32;
    let count = written.len() as u32;
    // A written variable stands, in a telescope of `first`, at its place.
    let over = move |first: u32| {
        move |level: u32, written: Array<(Token, u32, Hole)>, world: &Elaborating<'_>| {
            written
                .read(world)
                .iter()
                .position(|&(_, at_level, _)| at_level == level)
                .map_or(level, |place| first + place as u32)
        }
    };
    let telescope = |first: u32, world: &Elaborating<'b>| -> Result<Array<Binder>, Refusal> {
        let mut binders = Array::new();
        for (place, &(token, level, hole)) in written.read(world).iter().enumerate() {
            let depth = first + place as u32;
            let standing = |at_level: u32| over(first)(at_level, written, world);
            let type_ = rebound(at, hole, (depth, level, standing), world)?;
            binders = binders.with(
                Binder {
                    type_,
                    name: Some(growing.name(at.statement.token_text(token))),
                    mark: checker.scope_mark(at.scope, level),
                    constant: key_at(world.locals(at.locals), level),
                    default: Default::Written,
                },
                world,
            );
        }
        Ok(binders)
    };
    // Its type: the written variables to the type of the loop.
    let binders = telescope(outer, world)?;
    let result = {
        let depth = outer + count;
        let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
        growing
            .unknown(depth, value_type, &renaming)
            .map_err(|_| at.fault(world, Wrong::Malformed))?
    };
    let join_type = growing.function_type(Kind::Runs, binders.read(world), result);
    let join_value = value_at(checker.asked_at(at.scope, join_type), join_type, checker).await?;
    // Its function, under its name: each binder a written variable again,
    // with a type hole of its own a write in the body reads.
    let mut inside = checker.scope_bound(at.scope, join_value, None);
    let named = Local::Join {
        node: at.node,
        name: Some(name),
    };
    let mut inside_locals = world.locals_then(at.locals, &[named]);
    let mut function_binders = Array::new();
    for index in indices(0..count as usize) {
        let binder = binders.read(world)[index];
        let depth = outer + 1 + index as u32;
        let (token, level, hole) = written.read(world)[index];
        let standing = move |at_level: u32| match at_level < outer {
            true => over(outer + 1)(at_level, written, world),
            false => at_level + 1,
        };
        let type_ = rebound(at, hole, (depth, level, standing), world)?;
        let of = crate::holes::Stands::Node {
            statement: at.index,
            node: at.node,
            reading: at.reading,
            locals: at.locals,
        };
        let place = crate::holes::place_of(at.index, at.node);
        let own = crate::holes::told(acting, (of, place), (inside, type_), world).await?;
        let type_value = value_at(checker.asked_at(inside, type_), type_, checker).await?;
        inside = checker.scope_bound(inside, type_value, binder.mark);
        let local = Local::Value {
            name: Some(token),
            type_: Some(own),
            key: binder.constant,
            value: None,
        };
        inside_locals = world.locals_then(inside_locals, &[local]);
        function_binders = function_binders.with(Binder { type_, ..binder }, world);
    }
    let exit = around.map_or(To::Value, |around| around.to);
    let looping = world.loopings.intern(Looping {
        node: at.node,
        level: outer,
        written: world.written.intern(written_names.read(world).into()),
        exit,
    });
    let ends = world.ends.intern(Ends {
        to: exit,
        looping: Some(looping),
    });
    let (_, body) = part(
        (at, acting),
        (body, Reading::End(ends)),
        (inside, inside_locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let function_kind = Kinded::Waits(kind_hole((at, acting), KindOf::Function, world).await?);
    let function = growing.function(function_kind, function_binders.read(world), body);
    let ends = match (unbounded, loop_calls_itself(at.statement, at.node)) {
        (true, _) => JoinEnds::Unbounded,
        (false, true) => ending(at, (at.node, count), world)?,
        // A key written in a loop stops at it (`language/values.md`,
        // Constants that change), which the checker says of a join point
        // that calls itself alone.
        (false, false) if binders.read(world).iter().any(|binder| binder.constant) => {
            let wrong = Wrong::Unwritten("a key a loop that calls itself nowhere writes");
            return Err(at.fault(world, wrong));
        }
        (false, false) => JoinEnds::Order(Vec::new()),
    };
    // The loop is entered with the current values.
    let entry = current_call(at, (outer + 1, outer), written_names.read(world), world)?;
    let statement = Bound::Join {
        type_: join_type,
        value: function,
        ends,
    };
    let label = Some(growing.name(at.statement.token_text(name)));
    let term = growing.sequence(&[statement], &[label], entry);
    crate::forms::written(at, term, acting, world).await
}

/// Whether a name of the written variables `written` stands in the
/// statement after the loop `node`: its result would be opened. O(the
/// tokens of the statement).
fn read_after(
    statement: Statement<'_>,
    node: Node,
    written: Array<(Token, u32, Hole)>,
    world: &Elaborating<'_>,
) -> bool {
    let end = statement.first_token(node).index() + statement.token_count(node);
    let texts: Vec<&str> = written
        .read(world)
        .iter()
        .map(|&(name, _, _)| statement.token_text(name))
        .collect();
    statement
        .tokens(statement.root())
        .filter(|token| token.index() >= end)
        .any(|token| {
            statement.token_kind(token) == luminus_syntax::TokenKind::Name
                && texts.contains(&statement.token_text(token))
        })
}

/// The call, where `depth` variables stand, of the join point of the level
/// `level` with the current value of each of the written variables
/// `written`: the innermost variable of its name in the scope of `at`.
fn current_call(
    at: At<'_>,
    (depth, level): (u32, u32),
    written: &[Token],
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let growing = world.world.growing();
    let callee = growing
        .variable(depth, depth - 1 - level)
        .map_err(|_| at.fault(world, Wrong::Malformed))?;
    let arguments = current_values(at, depth, written, world)?;
    Ok(growing.application(callee, &arguments))
}

/// An end of a part read as one (`Reading::End`): a call of the innermost
/// loop is the call of its join point with the current written variables,
/// `name.break(e)` its exit with `e`, and any other value is handed on as
/// the ends say (`joins.rs`, `ended`). `name.break()` exits with the value
/// of its type with every entry left out (`language/syntax.md`, Blocks). A
/// jump of another loop and a call of the loop with entries are counted
/// apart.
#[waits]
pub(crate) fn end_form<'w, 'b>(
    action: crate::holes::Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Reading::End(ends) = at.reading else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let ends = *world.ends.get(ends);
    let depth = world.locals(at.locals).len() as u32;
    let (to, value) = match jump(at, ends.looping, world)? {
        Jump::Call(looping) => {
            let written = world.written.get(looping.written);
            let call = current_call(at, (depth, looping.level), written, world)?;
            return crate::forms::written(at, call, acting, world).await;
        }
        Jump::Break(looping, value) => (looping.exit, value),
        Jump::Value => (ends.to, Some(at.node)),
    };
    // A statement that drops its value takes none: a value there runs and
    // is dropped, as a statement `e;` drops it.
    let read = match (value, to.takes_value()) {
        (Some(node), true) => Some((node, Reading::Value)),
        (None, true) => Some((at.node, Reading::NoValue)),
        (None, false) => None,
        (Some(node), false) => {
            let term = dropped((at, acting), (node, to), world).await?;
            return crate::forms::written(at, term, acting, world).await;
        }
    };
    let value = match read {
        Some(read) => Some(
            part(
                (at, acting),
                read,
                (at.scope, at.locals, TypeOfHole::Made),
                world,
            )
            .await?
            .1,
        ),
        None => None,
    };
    let term = ended(at, to, value, world)?;
    crate::forms::written(at, term, acting, world).await
}

/// The end `at` whose value `node` goes nowhere, `to` taking none: the value
/// bound with no name, of a type it decides, then handed on.
#[waits]
fn dropped<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (node, to): (Node, To),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let of = world.stands.intern(crate::holes::Stands::Node {
        statement: at.index,
        node,
        reading: Reading::Inferred,
        locals: at.locals,
    });
    let unwritten = crate::holes::Stands::Unwritten {
        of,
        place: crate::holes::place_of(at.index, node),
        told: false,
    };
    let type_hole =
        crate::holes::made(acting, unwritten, (at.scope, TypeOfHole::None), world).await?;
    let (_, value) = part(
        (at, acting),
        (node, Reading::Inferred),
        (at.scope, at.locals, TypeOfHole::Given(type_hole)),
        world,
    )
    .await?;
    let type_ = at.mention(world, type_hole)?;
    let type_value = value_at(checker.asked_at(at.scope, type_), type_, checker).await?;
    let after = At {
        scope: checker.scope_bound(at.scope, type_value, None),
        locals: world.locals_with(at.locals, &[None]),
        ..at
    };
    let call = ended(after, to, None, world)?;
    let bound = Bound::Bind {
        type_,
        mark: None,
        constant: false,
        value,
    };
    Ok(world.world.growing().sequence(&[bound], &[None], call))
}

/// What an end is: a call of the innermost loop, its `name.break(e)`, with
/// the node of `e`, none for `name.break()`, or a value handed on.
enum Jump {
    Call(Looping),
    Break(Looping, Option<Node>),
    Value,
}

/// What the end `at`, inside the loop `looping` where it is in one, is
/// (`end_form`).
fn jump(
    at: At<'_>,
    looping: Option<luminus_structures::Handle<Looping>>,
    world: &Elaborating<'_>,
) -> Result<Jump, Refusal> {
    let statement = at.statement;
    let luminus_syntax::Expression::Operand { primary, postfixes } = statement.expression(at.node)
    else {
        return Ok(Jump::Value);
    };
    let locals = world.locals(at.locals);
    let named = statement.kind(primary) == NodeKind::Name;
    let joined = locals.iter().rposition(|local| {
        named
            && matches!(local, Local::Join { name: Some(name), .. }
                if statement.token_text(*name) == statement.node_text(primary))
    });
    let Some(level) = joined else {
        return Ok(Jump::Value);
    };
    let innermost = looping.map(|looping| *world.loopings.get(looping));
    let looping = match (locals[level], innermost) {
        (Local::Join { node, .. }, Some(looping)) if node == looping.node => looping,
        (Local::Join { node, .. }, _) if statement.kind(node) == NodeKind::Loop => {
            let wrong = Wrong::Unwritten("a jump of a loop around another");
            return Err(at.fault(world, wrong));
        }
        _ => return Ok(Jump::Value),
    };
    let postfixes: Vec<luminus_syntax::Postfix<'_>> = postfixes
        .map(|postfix| statement.postfix(postfix))
        .collect();
    match postfixes[..] {
        [luminus_syntax::Postfix::Call(entries)] if entries.count() == 0 => Ok(Jump::Call(looping)),
        [
            luminus_syntax::Postfix::Break,
            luminus_syntax::Postfix::Call(entries),
        ] => {
            let entries: Vec<Node> = entries.collect();
            match entries[..] {
                [entry] => Ok(Jump::Break(looping, Some(statement.entry(entry).value))),
                [] => Ok(Jump::Break(looping, None)),
                _ => Err(at.fault(world, Wrong::Malformed)),
            }
        }
        _ => Err(at.fault(world, Wrong::Unwritten("a call of a loop with entries"))),
    }
}
