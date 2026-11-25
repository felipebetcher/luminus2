//! A function bound by a statement and called at each end, a join point
//! (`language/values.md`, `loop`, The translation; the fourth mechanism of
//! `scratchpad/kernel-on-machine/design.md`, step 8.4). The core's join
//! point is a statement of a sequence (`SequenceStatement::Join`): a
//! function typed in its scope, under its own name, which stands only as
//! the function of a call.
//!
//! - **Its binders** are written again from holes made once: each binder
//!   the source writes is a type hole over the scope of the binders before
//!   it, mentioned in the join point's type and in its function under a
//!   renaming that sends each binder to the binder of the join point that
//!   stands for it (`rebound`). A node is read once.
//! - **Its name** is a variable of the scopes inside it, `Local::Join`, so
//!   a name, `self` or a label finds it; a call of it reads its type off
//!   the scope (`entries.rs`, `called`), since the checker gives a join
//!   point's name no type where it is no callee.
//! - **A function inside a body** (`language/syntax.md`, Functions) is a
//!   function of a declared type, checked and never inferred: its type is
//!   its signature, which its hole's type is required to be, as a tuple's
//!   own type is (`tuples.rs`). One whose body calls it, by `self` outside
//!   a function inside it or by its label anywhere, binds its body to a
//!   join point of its binders, and the function calls it with them, so
//!   the function stays a value (`language/values.md`, How it ends).
//! - **The list a join point goes down by** is found by the search of the
//!   recursion's lists (`Ending`), which the core does not run: the measure
//!   hands it today's.
//!
//! Time: O(the binders) holes for a function, and for one that calls
//! itself O(the binders × the scope) for the renamings, beside a walk of
//! its body's nodes to find whether it calls itself.

use luminus_checker::{Comparison, Scope, Wrong, value_at};
use luminus_rules::{Acting, Array, Hole, Refusal, indices, require, waits};
use luminus_syntax::{Node, NodeKind, Statement, Token};
use luminus_terms::{Binder, Bound, Default, JoinEnds, Kind, Kinded, Term};

use crate::Elaborating;
use crate::forms::{At, BinderHoles, binders_holed, function_type_kind_hole, kind_hole, part};
use crate::holes::{KindOf, Local, Locals, Reading, TypeOfHole};

/// A function written inside a body, `function`, a node of `at`'s
/// statement, of its parts as written, of the kind `marked` or a kind
/// hole; its label where it writes one.
#[derive(Clone, Copy)]
pub(crate) struct Inner {
    pub function: Node,
    pub label: Option<Token>,
    pub binders: Array<Node>,
    pub result: Option<Node>,
    pub body: Node,
    pub marked: Option<Kind>,
}

/// The term a function inside a body writes: the function, whose hole's
/// type is required to be its signature; where its body calls it, the
/// function over a join point of its body.
#[waits]
pub(crate) fn inner<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    inner: Inner,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let first = world.locals(at.locals).len() as u32;
    let (binders, holes, scope, locals) =
        binders_holed((at, acting), inner.binders, (at.scope, at.locals), world).await?;
    let (result_hole, result) = match inner.result {
        Some(result) => {
            part(
                (at, acting),
                (result, Reading::Result(first)),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?
        }
        // A function with no `->` gives `Unit`: a hole of its own told it,
        // which a join point mentions again as any result.
        None => {
            let unit = crate::forms::functions::unit_written(at, world)?;
            let of = crate::holes::Stands::Node {
                statement: at.index,
                node: inner.function,
                reading: Reading::Value,
                locals,
            };
            let place = crate::holes::place_of(at.index, inner.function);
            let hole = crate::holes::told(acting, (of, place), (scope, unit), world).await?;
            (hole, At { locals, ..at }.mention(world, hole)?)
        }
    };
    // Where a function type is expected, a function that writes no kind
    // has the kind of that type; where none is, the language's rule finds
    // it from its signature (`language/theory.md`, Three kinds of
    // function). Its signature is of its kind.
    let alone = matches!(at.reading, Reading::Inferred | Reading::Subject);
    // A function with no value, where nothing is expected of it, runs.
    let (kind, found) = match (inner.marked, inner.result, alone) {
        (Some(kind), _, _) => (Kinded::Is(kind), None),
        (None, None, true) => (Kinded::Is(Kind::Runs), None),
        (None, _, true) => {
            let hole = function_type_kind_hole((at, acting), world).await?;
            (Kinded::Waits(hole.hole()), Some(hole))
        }
        (None, _, false) => (
            Kinded::Waits(kind_hole((at, acting), KindOf::Function, world).await?),
            None,
        ),
    };
    let written = checker.growing();
    let signature = written.function_type(kind, binders.read(world), result);
    if let Some(hole) = found {
        crate::forms::functions::kind_found((at.scope, signature, hole), world).await?;
    }
    // Checked and never inferred: its type is its signature.
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let type_ = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, type_);
    let hole_type = value_at(asked, type_, checker).await?;
    let declared = value_at(checker.asked_at(at.scope, signature), signature, checker).await?;
    let same = (asked.context(), hole_type, declared, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    let body = match calls_itself(at.statement, inner) {
        false => {
            let (_, body) = part(
                (at, acting),
                (inner.body, Reading::Value),
                (scope, locals, TypeOfHole::Made),
                world,
            )
            .await?;
            body
        }
        true => {
            // The holes of its signature are mentioned again under a
            // renaming.
            let mut renamable = Array::new();
            for index in indices(0..holes.len()) {
                let holes = holes.read(world)[index];
                let type_ = crate::holes::renamable(acting, holes.type_, world).await?;
                let default = match holes.default {
                    Some(default) => Some(crate::holes::renamable(acting, default, world).await?),
                    None => None,
                };
                renamable = renamable.with(BinderHoles { type_, default }, world);
            }
            let result = crate::holes::renamable(acting, result_hole, world).await?;
            let written_inner = Written {
                holes: renamable,
                binders,
                result,
                kind,
            };
            joined((at, acting), inner, written_inner, (scope, locals), world).await?
        }
    };
    Ok(written.function(kind, binders.read(world), body))
}

/// What a function inside a body wrote of its signature: the holes of its
/// binders, the binders, its result's hole and its kind.
#[derive(Clone, Copy)]
struct Written {
    holes: Array<BinderHoles>,
    binders: Array<Binder>,
    result: Hole,
    kind: Kinded<Hole>,
}

/// The body of a function inside a body that calls itself, at `scope` with
/// the names `locals`, under its binders: a join point of the binders,
/// whose function's body is the function's, called with the binders.
#[waits]
fn joined<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    inner: Inner,
    written_inner: Written,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let outer = world.locals(at.locals).len() as u32;
    let count = written_inner.binders.len() as u32;
    let depth = outer + count;
    // Each binder of the function stands for the one of its place; the
    // scope outside the function stands for itself.
    let standing = move |first: u32| {
        move |level: u32| match level < outer {
            true => level,
            false => first + level - outer,
        }
    };
    // The join point's type, under the function's binders.
    let mut type_binders = Array::new();
    for index in indices(0..count as usize) {
        let binder = rebound_binder(
            at,
            (written_inner, index),
            (depth + index as u32, standing(depth)),
            world,
        )?;
        type_binders = type_binders.with(binder, world);
    }
    let result = rebound(
        at,
        written_inner.result,
        (depth + count, depth, standing(depth)),
        world,
    )?;
    // The join point is the function's body: of the function's kind.
    let join_type = written.function_type(written_inner.kind, type_binders.read(world), result);
    let join_value = value_at(checker.asked_at(scope, join_type), join_type, checker).await?;
    // Its function, under its own name, and its binders.
    let mut inside = checker.scope_bound(scope, join_value, None);
    let name = Local::Join {
        node: inner.function,
        name: inner.label,
    };
    let mut inside_locals = world.locals_then(locals, &[name]);
    let first = depth + 1;
    let mut function_binders = Array::new();
    for index in indices(0..count as usize) {
        let binder = rebound_binder(
            at,
            (written_inner, index),
            (first + index as u32, standing(first)),
            world,
        )?;
        let type_value = value_at(
            checker.asked_at(inside, binder.type_),
            binder.type_,
            checker,
        )
        .await?;
        inside = checker.scope_bound(inside, type_value, binder.mark);
        let token = binder_name(at, inner.binders.read(world)[index]);
        inside_locals = world.locals_with(inside_locals, &[token]);
        function_binders = function_binders.with(binder, world);
    }
    let (_, body) = part(
        (at, acting),
        (inner.body, Reading::Value),
        (inside, inside_locals, TypeOfHole::Made),
        world,
    )
    .await?;
    // A function that writes no kind has the kind of the type it is
    // checked against: its join point's.
    let function_kind = Kinded::Waits(kind_hole((at, acting), KindOf::Function, world).await?);
    let function = written.function(function_kind, function_binders.read(world), body);
    let ends = ending(at, (inner.function, count), world)?;
    // The function calls its join point with its binders.
    let malformed = || at.fault(world, Wrong::Malformed);
    let callee = written.variable(depth + 1, 0).map_err(|_| malformed())?;
    let mut arguments = Vec::with_capacity(count as usize);
    for index in 0..count {
        arguments.push(
            written
                .variable(depth + 1, count - index)
                .map_err(|_| malformed())?,
        );
    }
    let call = written.application(callee, &arguments);
    let label = inner
        .label
        .map(|label| written.name(at.statement.token_text(label)));
    let statement = Bound::Join {
        type_: join_type,
        value: function,
        ends,
    };
    Ok(written.sequence(&[statement], &[label], call))
}

/// The binder `index` of a function inside a body, written again at
/// `depth`, the binders before it sent by `standing`, a map of the levels
/// of the scope it was written in to those where it is written again.
fn rebound_binder(
    at: At<'_>,
    (written_inner, index): (Written, usize),
    (depth, standing): (u32, impl Fn(u32) -> u32),
    world: &Elaborating<'_>,
) -> Result<Binder, Refusal> {
    let outer = world.locals(at.locals).len() as u32;
    let written_at = outer + index as u32;
    let holes = written_inner.holes.read(world)[index];
    let binder = written_inner.binders.read(world)[index];
    let type_ = rebound(at, holes.type_, (depth, written_at, &standing), world)?;
    let default = match (binder.default, holes.default) {
        (Default::Given(_), Some(hole)) => {
            Default::Given(rebound(at, hole, (depth, written_at, &standing), world)?)
        }
        (default, _) => default,
    };
    Ok(Binder {
        type_,
        default,
        ..binder
    })
}

/// The mention of `hole`, a hole of a scope of `written_at` variables,
/// where `depth` variables stand, each variable of its scope sent by
/// `standing` to its level there.
pub(crate) fn rebound(
    at: At<'_>,
    hole: Hole,
    (depth, written_at, standing): (u32, u32, impl Fn(u32) -> u32),
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let renaming: Vec<u32> = (0..written_at)
        .map(|level| depth - 1 - standing(level))
        .collect();
    world
        .world
        .growing()
        .unknown(depth, hole, &renaming)
        .map_err(|_| at.fault(world, Wrong::Malformed))
}

/// The name a binder node gives.
fn binder_name(at: At<'_>, node: Node) -> Option<Token> {
    match at.statement.binder(node) {
        luminus_syntax::BinderForm::Binder { name, .. } => Some(name),
        _ => None,
    }
}

/// How the join point of `node`, a function or a loop of `at`'s statement
/// that calls itself, of `binders` binders, ends: the list its calls go
/// down by, which the search of the recursion's lists finds from the calls
/// its body makes. The core does not run it: the frame gives the lists of
/// the join points of each statement that call themselves, in the order of
/// the source (`Frame::join_list`), where its maker found them. A join
/// point with none, or whose list goes down by a binder it lacks, a
/// measure's fuel, is counted apart.
fn ending(
    at: At<'_>,
    (node, binders): (Node, u32),
    world: &Elaborating<'_>,
) -> Result<JoinEnds, Refusal> {
    let place = joins_before(at.statement, node);
    let Some(list) = world.syntax.frame.join_list(at.index, place) else {
        return Err(at.fault(
            world,
            Wrong::Unwritten("the list a join point goes down by"),
        ));
    };
    if list.iter().any(|&position| position >= binders) {
        return Err(at.fault(
            world,
            Wrong::Unwritten("a join point that goes down by a measure"),
        ));
    }
    Ok(JoinEnds::Order(list.to_vec()))
}

/// How many join points that call themselves and are not `unbounded`
/// stand before `node` in `statement`, in the order of the source: each
/// function inside a body that calls itself, and each `loop` that calls
/// itself. O(the nodes of the statement).
fn joins_before(statement: Statement<'_>, node: Node) -> usize {
    let mut count = 0;
    let root = statement.root();
    let whole = match statement.statement(root) {
        luminus_syntax::StatementForm::Definition { value, .. } => Some(value),
        _ => None,
    };
    let mut work = vec![root];
    while let Some(at) = work.pop() {
        if at == node {
            return count;
        }
        let joined = match statement.kind(at) {
            NodeKind::Function => {
                !is_whole(statement, whole, at)
                    && function_parts(statement, at)
                        .is_some_and(|inner| calls_itself(statement, inner))
            }
            NodeKind::Loop => loop_calls_itself(statement, at),
            _ => false,
        };
        count += usize::from(joined);
        let children: Vec<Node> = statement.children(at).collect();
        work.extend(children.into_iter().rev());
    }
    count
}

/// Whether the function `node` is the whole value of its definition,
/// `whole`, under its marks: a member, no join point.
fn is_whole(statement: Statement<'_>, whole: Option<Node>, node: Node) -> bool {
    let mut at = whole;
    while let Some(value) = at {
        if value == node {
            return true;
        }
        at = match statement.expression(value) {
            luminus_syntax::Expression::Marked { operand, .. } => Some(operand),
            _ => None,
        };
    }
    false
}

/// The parts of a function with a body, as `Inner` holds them.
fn function_parts(statement: Statement<'_>, node: Node) -> Option<Inner> {
    let luminus_syntax::Expression::Function {
        name, result, body, ..
    } = statement.expression(node)
    else {
        return None;
    };
    Some(Inner {
        function: node,
        label: name,
        binders: Array::new(),
        result,
        body: body?,
        marked: None,
    })
}

/// Whether the `loop` `node`, not `unbounded`, calls itself: its name,
/// called, inside its body. O(the nodes of the body).
fn loop_calls_itself(statement: Statement<'_>, node: Node) -> bool {
    let luminus_syntax::Expression::Loop {
        name,
        unbounded: false,
        body,
        ..
    } = statement.expression(node)
    else {
        return false;
    };
    let name = statement.token_text(name);
    let mut work = vec![body];
    while let Some(at) = work.pop() {
        if let luminus_syntax::Expression::Operand { primary, postfixes } = statement.expression(at)
            && statement.kind(primary) == NodeKind::Name
            && statement.node_text(primary) == name
            && postfixes.clone().next().is_some_and(|first| {
                matches!(statement.postfix(first), luminus_syntax::Postfix::Call(_))
            })
        {
            return true;
        }
        work.extend(statement.children(at));
    }
    false
}

/// Whether the body of the function `inner` calls it: names `self`
/// outside a function inside it, or its label anywhere. O(the nodes of the
/// body).
fn calls_itself(statement: Statement<'_>, inner: Inner) -> bool {
    let label = inner.label.map(|label| statement.token_text(label));
    let mut work = vec![(inner.body, true)];
    while let Some((node, own)) = work.pop() {
        match statement.kind(node) {
            NodeKind::SelfValue if own => return true,
            NodeKind::Name if label.is_some_and(|label| statement.node_text(node) == label) => {
                return true;
            }
            _ => {}
        }
        let inside = own && statement.kind(node) != NodeKind::Function;
        work.extend(statement.children(node).map(|child| (child, inside)));
    }
    false
}

/// A body that two leaves of a decision tree that are code take
/// (`matches.rs`): its branch, its body, its pattern, and the names its row
/// binds, in the order its first leaf binds them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Shared {
    pub branch: u32,
    pub body: Node,
    pub pattern: Node,
    pub names: Array<Token>,
}

/// The join point of a shared body: its branch, the level of its name, the
/// names of its row in the order of its binders, the level of each value
/// used once around it that it carries, in the order of the scope, and the
/// hole of the type of each binder, over the scope of its name and the
/// binders before it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RowJoin {
    pub branch: u32,
    pub level: u32,
    pub names: Array<Token>,
    pub carried: Array<u32>,
    pub holes: Array<Hole>,
}

/// The join points of the bodies `shared`, bound in that order where `at`
/// stands, the `match` whose motive is `motive` written under them
/// (`language/syntax.md`, Rows): each a function of the names of its row,
/// each of a type hole its calls decide, and of each value used once around
/// it that its body names, to the type of the `match` (its hole's, or its
/// motive where its hole has no type), its body checked
/// once with its names as variables. The type and the function of each,
/// each join point, and the scope and the names under all of them.
#[waits]
pub(crate) fn rows_joined<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (shared, motive): (Array<Shared>, Hole),
    world: &'w Elaborating<'b>,
) -> Result<(Array<(Term, Term)>, Array<RowJoin>, Scope, Locals), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let outer = world.locals(at.locals).len() as u32;
    let (mut scope, mut locals) = (at.scope, at.locals);
    let mut statements = Array::new();
    let mut joins = Array::new();
    for index in indices(0..shared.len()) {
        let one = shared.read(world)[index];
        let level = outer + index as u32;
        let carried = carried_by(at, (one.body, one.names), world).await?;
        // The type of each binder, a hole its calls decide, under the
        // binders before it.
        let count = one.names.len() + carried.len();
        let of = world.stands.intern(crate::holes::Stands::Node {
            statement: at.index,
            node: one.body,
            reading: Reading::Value,
            locals: at.locals,
        });
        let unwritten = crate::holes::Stands::Unwritten {
            of,
            place: crate::holes::place_of(at.index, one.pattern),
            told: false,
        };
        let mut inside = scope;
        let mut holes = Array::new();
        let mut binders = Array::new();
        for position in indices(0..count) {
            let hole =
                crate::holes::made(acting, unwritten, (inside, TypeOfHole::None), world).await?;
            let depth = level + position as u32;
            let type_ = rebound(at, hole, (depth, depth, |level| level), world)?;
            let value = value_at(checker.asked_at(inside, type_), type_, checker).await?;
            let (name, mark) = match position.checked_sub(one.names.len()) {
                None => (Some(one.names.read(world)[position]), None),
                Some(carried_at) => {
                    let local = carried.read(world)[carried_at];
                    (
                        world.locals(at.locals)[local as usize].name(),
                        checker.scope_mark(at.scope, local),
                    )
                }
            };
            inside = checker.scope_bound(inside, value, mark);
            holes = holes.with(hole, world);
            binders = binders.with(
                Binder {
                    type_,
                    name: name.map(|name| written.name(at.statement.token_text(name))),
                    mark,
                    constant: false,
                    default: Default::Written,
                },
                world,
            );
        }
        // The type of the `match`: its hole's, which the type expected
        // tells before the `match` is read, where one is; the join point's
        // statement is checked before the `match`, whose motive only the
        // `match` decides.
        let result = {
            let depth = level + count as u32;
            let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
            written
                .unknown(depth, at.type_.unwrap_or(motive), &renaming)
                .map_err(|_| at.fault(world, Wrong::Malformed))?
        };
        let kind_at = At {
            node: one.body,
            scope,
            locals,
            ..at
        };
        // Code of the function around it: it runs where code runs, and
        // where nothing does the checker reads its body erased, as any
        // function's.
        let join_type = written.function_type(Kind::Runs, binders.read(world), result);
        let join_value = value_at(checker.asked_at(scope, join_type), join_type, checker).await?;
        // Its function, under its name: each binder's type the same hole.
        let named = Local::Join {
            node: one.body,
            name: None,
        };
        let joined_scope = checker.scope_bound(scope, join_value, None);
        let joined_locals = world.locals_then(locals, &[named]);
        let mut inside = joined_scope;
        let mut inside_locals = joined_locals;
        let mut function_binders = Array::new();
        for position in indices(0..count) {
            let binder = binders.read(world)[position];
            let depth = level + 1 + position as u32;
            let standing = move |at_level: u32| match at_level < level {
                true => at_level,
                false => at_level + 1,
            };
            let hole = holes.read(world)[position];
            let type_ = rebound(at, hole, (depth, level + position as u32, standing), world)?;
            let value = value_at(checker.asked_at(inside, type_), type_, checker).await?;
            inside = checker.scope_bound(inside, value, binder.mark);
            let token = match position.checked_sub(one.names.len()) {
                None => Some(one.names.read(world)[position]),
                Some(carried_at) => {
                    let local = carried.read(world)[carried_at];
                    world.locals(at.locals)[local as usize].name()
                }
            };
            inside_locals = world.locals_with(inside_locals, &[token]);
            function_binders = function_binders.with(Binder { type_, ..binder }, world);
        }
        let (_, body) = part(
            (at, acting),
            (one.body, Reading::Value),
            (inside, inside_locals, TypeOfHole::Made),
            world,
        )
        .await?;
        // A function that writes no kind has the kind of the type it is
        // checked against: its join point's.
        let function_kind = kind_hole((kind_at, acting), KindOf::Function, world).await?;
        let function = written.function(
            Kinded::Waits(function_kind),
            function_binders.read(world),
            body,
        );
        statements = statements.with((join_type, function), world);
        joins = joins.with(
            RowJoin {
                branch: one.branch,
                level,
                names: one.names,
                carried,
                holes,
            },
            world,
        );
        scope = joined_scope;
        locals = joined_locals;
    }
    Ok((statements, joins, scope, locals))
}

/// The values used once around `at` that `body` names, but `names`, which
/// its row binds: the levels of the variables of its scope whose name a
/// name of the body writes, the innermost of each name, of a type held
/// once where code runs. A join point is code of the function around it,
/// which reads all but these (`luminus_checker`, `uses.rs`, Captures), so
/// it is handed them. O(the nodes of the body and the variables of the
/// scope), and a question of the class of each named.
#[waits]
fn carried_by<'w, 'b>(
    at: At<'b>,
    (body, names): (Node, Array<Token>),
    world: &'w Elaborating<'b>,
) -> Result<Array<u32>, Refusal> {
    let statement = at.statement;
    let locals = world.locals(at.locals);
    let found = {
        let mut texts: Vec<&str> = Vec::new();
        let mut work = vec![body];
        while let Some(node) = work.pop() {
            if statement.kind(node) == NodeKind::Name {
                texts.push(statement.node_text(node));
            }
            work.extend(statement.children(node));
        }
        let bound: Vec<&str> = names
            .read(world)
            .iter()
            .map(|&name| statement.token_text(name))
            .collect();
        let mut seen: Vec<&str> = Vec::new();
        let mut found: Vec<u32> = Vec::new();
        for level in (0..locals.len()).rev() {
            let Local::Value {
                name: Some(name), ..
            } = locals[level]
            else {
                continue;
            };
            let text = statement.token_text(name);
            if !seen.contains(&text) && !bound.contains(&text) && texts.contains(&text) {
                found.push(level as u32);
            }
            seen.push(text);
        }
        found.reverse();
        Array::of(found, world)
    };
    let checker = &world.world;
    let mut carried = Array::new();
    let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
    let depth = locals.len() as u32;
    for index in indices(0..found.len()) {
        let level = found.read(world)[index];
        let Some(type_) = checker.type_of(asked.context(), depth - 1 - level) else {
            return Err(at.fault(world, Wrong::Malformed));
        };
        let runs = (type_, luminus_checker::Standing::Runs);
        let hold = luminus_checker::held_at(asked, runs, checker).await?;
        if matches!(
            hold,
            luminus_checker::Hold::Linear | luminus_checker::Hold::Tracked
        ) {
            carried = carried.with(level, world);
        }
    }
    Ok(carried)
}

/// The feature of the forms a join point writes on its own: a `loop`, and
/// an end of its body.
pub struct Joins;
impl luminus_rules::Feature for Joins {}

crate::forms::node_kinds!(Joins: LoopForm, EndForm);

pub(crate) fn listed<'w, 'b: 'w, R: luminus_rules::Rules<'w, Elaborating<'b>>>(
    feature: luminus_rules::Within<'w, Elaborating<'b>, Joins, R>,
) -> luminus_rules::Within<'w, Elaborating<'b>, Joins, impl luminus_rules::Rules<'w, Elaborating<'b>>>
{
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
    let at = crate::forms::at(action, world).await?;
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
    let at = crate::forms::at(action, world).await?;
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
