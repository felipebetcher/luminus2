//! A `loop` and an end of its body (`language/values.md`, `loop`, The
//! translation): a loop is a join point of its written variables
//! (`joins.rs`), bound where the loop stands and called with their
//! current values; its body is read with its ends as ends
//! (`Reading::End`), and an end calls the join point with the values its
//! written variables have there, or leaves the loop with its value.
//!
//! Time: O(the written variables) holes for a loop, beside a walk of its
//! body's nodes to find whether it calls itself; O(the written variables)
//! for an end.

use luminus_checker::{Wrong, value_at};
use luminus_rules::{Acting, Array, Feature, Hole, Refusal, Rules, Within, indices, waits};
use luminus_syntax::{Node, NodeKind, Statement, Token};
use luminus_terms::{Binder, Bound, Default, JoinEnds, Kind, Kinded, Term};

use crate::Elaborating;
use crate::forms::joins::{carried_by, ending, loop_calls_itself, rebound};
use crate::forms::{At, at, kind_hole, node_kinds, part};
use crate::holes::{KindOf, Local, Reading, TypeOfHole};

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
/// current values, whose result is the tuple of the written variables and
/// the value; the loop is the value. Its body is read with its ends as ends
/// (`Reading::End`). Each written variable's type is its binding's type
/// hole, read over the other written variables before it. A loop whose
/// written variables are read after it (whose result is opened), one with
/// invariants, and one that carries a value used once, are counted apart.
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
    // A loop that is a statement gives no value (`language/syntax.md`,
    // Blocks), what a block with no value gives.
    if is_statement(at.statement, at.node) {
        return Err(at.fault(world, Wrong::Unwritten("a loop that is a statement")));
    }
    let found = written_variables(at, body, world)?;
    // Each type is mentioned again under a renaming.
    let mut written = Array::new();
    for index in indices(0..found.len()) {
        let (token, level, hole) = found.read(world)[index];
        let hole = crate::holes::renamable(acting, hole, world).await?;
        written = written.with((token, level, hole), world);
    }
    if read_after(at.statement, at.node, written, world) {
        let wrong = Wrong::Unwritten("a loop whose written variables are read after it");
        return Err(at.fault(world, wrong));
    }
    let written_names = Array::of(written.read(world).iter().map(|&(name, _, _)| name), world);
    if !carried_by(at, (body, written_names), world)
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
                    constant: false,
                    default: Default::Written,
                },
                world,
            );
        }
        Ok(binders)
    };
    // Its type: the written variables to the tuple of them and the value.
    let binders = telescope(outer, world)?;
    let fields = telescope(outer + count, world)?;
    let value = {
        let depth = outer + 2 * count;
        let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
        growing
            .unknown(depth, value_type, &renaming)
            .map_err(|_| at.fault(world, Wrong::Malformed))?
    };
    let fields = fields.with(
        Binder {
            type_: value,
            name: Some(growing.name("value")),
            mark: None,
            constant: false,
            default: Default::Written,
        },
        world,
    );
    let result = growing.tuple_type(fields.read(world));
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
        };
        inside_locals = world.locals_then(inside_locals, &[local]);
        function_binders = function_binders.with(Binder { type_, ..binder }, world);
    }
    let looping = crate::holes::Looping {
        node: at.node,
        level: outer,
        written: world.written.intern(written_names.read(world).into()),
        value: value_type,
    };
    let reading = Reading::End(world.loopings.intern(looping));
    let (_, body) = part(
        (at, acting),
        (body, reading),
        (inside, inside_locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let function_kind = Kinded::Waits(kind_hole((at, acting), KindOf::Function, world).await?);
    let function = growing.function(function_kind, function_binders.read(world), body);
    let ends = match (unbounded, loop_calls_itself(at.statement, at.node)) {
        (true, _) => JoinEnds::Unbounded,
        (false, true) => ending(at, (at.node, count), world)?,
        (false, false) => JoinEnds::Order(Vec::new()),
    };
    // The loop is entered with the current values, and is the value its
    // result holds.
    let entry = current_call(at, (outer + 1, outer), written_names, world)?;
    let value = growing.projection(entry, count);
    let statement = Bound::Join {
        type_: join_type,
        value: function,
        ends,
    };
    let label = Some(growing.name(at.statement.token_text(name)));
    let term = growing.sequence(&[statement], &[label], value);
    crate::forms::written(at, term, acting, world).await
}

/// The variables of the scope of `at` the loop's body `body` writes, by
/// their names: each written by a write in the body, the innermost of its
/// name, in the order of the scope, with its level and its type hole. A
/// variable whose type is no hole is counted apart. O(the nodes of the
/// body and the variables of the scope).
fn written_variables(
    at: At<'_>,
    body: Node,
    world: &Elaborating<'_>,
) -> Result<Array<(Token, u32, Hole)>, Refusal> {
    let statement = at.statement;
    let mut texts: Vec<&str> = Vec::new();
    let mut work = vec![body];
    while let Some(node) = work.pop() {
        if let luminus_syntax::StatementForm::Write { name, .. } = statement.statement(node) {
            texts.push(statement.token_text(name));
        }
        work.extend(statement.children(node));
    }
    let locals = world.locals(at.locals);
    let mut found: Vec<(Token, u32, Hole)> = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for level in (0..locals.len()).rev() {
        let Some(name) = locals[level].name() else {
            continue;
        };
        let text = statement.token_text(name);
        if seen.contains(&text) {
            continue;
        }
        seen.push(text);
        if !texts.contains(&text) {
            continue;
        }
        match locals[level] {
            Local::Value {
                type_: Some(hole), ..
            } => found.push((name, level as u32, hole)),
            _ => {
                let wrong = Wrong::Unwritten("a written variable of no type hole");
                return Err(at.fault(world, wrong));
            }
        }
    }
    found.reverse();
    Ok(Array::of(found, world))
}

/// Whether `node` is a statement of a block, whose value is dropped: an
/// item that is not the block's value. O(the nodes of the statement).
fn is_statement(statement: Statement<'_>, node: Node) -> bool {
    let mut work = vec![statement.root()];
    while let Some(at) = work.pop() {
        if let luminus_syntax::Expression::Block { items, has_value } = statement.expression(at) {
            let items: Vec<Node> = items.collect();
            if let Some(place) = items.iter().position(|&item| item == node) {
                return place + 1 < items.len() || !has_value;
            }
        }
        work.extend(statement.children(at));
    }
    false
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
    written: Array<Token>,
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let growing = world.world.growing();
    let malformed = || at.fault(world, Wrong::Malformed);
    let callee = growing
        .variable(depth, depth - 1 - level)
        .map_err(|_| malformed())?;
    let arguments = current_values(at, depth, written, world)?;
    Ok(growing.application(callee, &arguments))
}

/// The current value of each of the written variables `written` where
/// `depth` variables stand, in the scope of `at`.
fn current_values(
    at: At<'_>,
    depth: u32,
    written: Array<Token>,
    world: &Elaborating<'_>,
) -> Result<Vec<Term>, Refusal> {
    let growing = world.world.growing();
    let locals = world.locals(at.locals);
    let mut values = Vec::new();
    for &name in written.read(world) {
        let text = at.statement.token_text(name);
        let level = locals
            .iter()
            .rposition(|local| {
                local
                    .name()
                    .is_some_and(|name| at.statement.token_text(name) == text)
            })
            .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
        values.push(
            growing
                .variable(depth, depth - 1 - level as u32)
                .map_err(|_| at.fault(world, Wrong::Malformed))?,
        );
    }
    Ok(values)
}

/// An end of the body of a loop (`Reading::End`): a call of the loop is the
/// call of its join point with the current written variables, and
/// `name.break(e)` and any other value the tuple of them and the value. A
/// jump of another loop, a call of the loop with entries, and a loop left
/// with no value are counted apart.
#[waits]
pub(crate) fn end_form<'w, 'b>(
    action: crate::holes::Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Reading::End(looping) = at.reading else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let looping = *world.loopings.get(looping);
    let written = Array::of(world.written.get(looping.written).iter().copied(), world);
    let growing = world.world.growing();
    let depth = world.locals(at.locals).len() as u32;
    let value_node = match jump(at, looping, world)? {
        Jump::Call => {
            let call = current_call(at, (depth, looping.level), written, world)?;
            return crate::forms::written(at, call, acting, world).await;
        }
        Jump::Value(node) => node,
    };
    let Some(value_node) = value_node else {
        return Err(at.fault(world, Wrong::Unwritten("a loop left with no value")));
    };
    let (_, value) = part(
        (at, acting),
        (value_node, Reading::Value),
        (at.scope, at.locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let term = {
        let mut fields = current_values(at, depth, written, world)?;
        fields.push(value);
        growing.tuple(&fields)
    };
    crate::forms::written(at, term, acting, world).await
}

/// What an end of the body of `looping` is: a call of the loop, or a value
/// it leaves with, the node of `name.break(e)`'s value or of the end; none
/// for `name.break()`.
enum Jump {
    Call,
    Value(Option<Node>),
}

/// What the end `at` of the body of `looping` is (`end_form`).
fn jump(
    at: At<'_>,
    looping: crate::holes::Looping,
    world: &Elaborating<'_>,
) -> Result<Jump, Refusal> {
    let statement = at.statement;
    let luminus_syntax::Expression::Operand { primary, postfixes } = statement.expression(at.node)
    else {
        return Ok(Jump::Value(Some(at.node)));
    };
    let locals = world.locals(at.locals);
    let named = statement.kind(primary) == NodeKind::Name;
    let joined = locals.iter().rposition(|local| {
        named
            && matches!(local, Local::Join { name: Some(name), .. }
                if statement.token_text(*name) == statement.node_text(primary))
    });
    let Some(level) = joined else {
        return Ok(Jump::Value(Some(at.node)));
    };
    if !matches!(locals[level], Local::Join { node, .. } if node == looping.node) {
        return Err(at.fault(world, Wrong::Unwritten("a jump of a loop around another")));
    }
    let postfixes: Vec<luminus_syntax::Postfix<'_>> = postfixes
        .map(|postfix| statement.postfix(postfix))
        .collect();
    match postfixes[..] {
        [luminus_syntax::Postfix::Call(entries)] if entries.count() == 0 => Ok(Jump::Call),
        [
            luminus_syntax::Postfix::Break,
            luminus_syntax::Postfix::Call(entries),
        ] => {
            let entries: Vec<Node> = entries.collect();
            match entries[..] {
                [entry] => Ok(Jump::Value(Some(statement.entry(entry).value))),
                [] => Ok(Jump::Value(None)),
                _ => Err(at.fault(world, Wrong::Malformed)),
            }
        }
        _ => Err(at.fault(world, Wrong::Unwritten("a call of a loop with entries"))),
    }
}
