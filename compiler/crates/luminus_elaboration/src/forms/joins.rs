//! A function bound by a statement and called at each end, a join point
//! (`language/values.md`, `loop`, The translation; the fourth mechanism of
//! `scratchpad/kernel-on-machine/design.md`, step 8.4). The core's join
//! point is a statement of a sequence (`SequenceStatement::Join`): a
//! function typed in its scope, under its own name, which stands only as
//! the function of a call. It is the one mechanism the forms that bind one
//! share: a function inside a body that calls itself (`functions.rs`), a
//! body two rows of a `match` take (`patterns.rs`), a `loop` (`loops.rs`)
//! and the rest of a block after a statement whose value goes on through
//! it, a label (`functions.rs`).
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
//! - **A function inside a body that calls itself**, by `self` outside a
//!   function inside it or by its label anywhere, binds its body to a join
//!   point of its binders, and the function calls it with them, so the
//!   function stays a value (`language/values.md`, How it ends).
//! - **The list a join point goes down by** is found by the search of the
//!   recursion's lists (`Ending`), which the core does not run: the measure
//!   hands it today's.
//! - **A label** (`language/values.md`, `loop`, The translation;
//!   `language/syntax.md`, Blocks) is a join point whose body is the rest
//!   of its sequence (`JoinEnds::Rest`), and whose value, the entry, is the
//!   statement's: a `loop`, or a block or a `match` that writes a variable
//!   around it or holds a jump of a loop (`labels`). Its parameters are the
//!   variables the entry writes and the values used once the rest names,
//!   each at its type read over the others before it, as a loop's written
//!   variables are, then the value where the statement binds it. The entry
//!   is read with its ends as ends (`Reading::End`): each calls the label
//!   with the current values, the innermost variable of each name, and its
//!   value (`ended`). Where paths meet, the checker reads a key passed
//!   there inside a branch it does not decide (LUS2034), so each parameter
//!   is a key where its variable is one. This is Kennedy's `letcont`
//!   ("Compiling with continuations, continued", ICFP 2007), as the
//!   checker's label is.
//!
//! Time: for a function that calls itself O(the binders × the scope) for
//! the renamings, beside a walk of its body's nodes to find whether it
//! calls itself. For a label, O(the nodes of its entry and of the rest)
//! to find what it hands on, and O(what it hands on × the scope) for the
//! renamings; O(what it hands on) at each end.

use luminus_checker::{Scope, Wrong, value_at};
use luminus_rules::{Acting, Array, Hole, Refusal, indices, waits};
use luminus_syntax::{Node, NodeKind, Statement, Token};
use luminus_terms::{Binder, Bound, Default, JoinEnds, Kind, Kinded, Term};

use crate::Elaborating;
use crate::forms::{At, BinderHoles, kind_hole, part};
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

/// What a function inside a body wrote of its signature: the holes of its
/// binders, the binders, its result's hole and its kind.
#[derive(Clone, Copy)]
pub(crate) struct Written {
    pub holes: Array<BinderHoles>,
    pub binders: Array<Binder>,
    pub result: Hole,
    pub kind: Kinded<Hole>,
}

/// The body of a function inside a body that calls itself, at `scope` with
/// the names `locals`, under its binders: a join point of the binders,
/// whose function's body is the function's, called with the binders.
#[waits]
pub(crate) fn joined<'w, 'b>(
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
pub(crate) fn ending(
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
pub(crate) fn loop_calls_itself(statement: Statement<'_>, node: Node) -> bool {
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
pub(crate) fn calls_itself(statement: Statement<'_>, inner: Inner) -> bool {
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
/// (`patterns.rs`): its branch, its body, its pattern, the names its row
/// binds, in the order its first leaf binds them, and the type of each fact
/// it has on each path, a hole of the scope where the tree stands, which
/// each leaf proves where it stands.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Shared {
    pub branch: u32,
    pub body: Node,
    pub pattern: Node,
    pub names: Array<Token>,
    pub facts: Array<Hole>,
}

/// The join point of a shared body: its branch, the level of its name, the
/// names of its row in the order of its binders, the level of each value
/// used once around it that it carries, in the order of the scope, and the
/// hole of the type of each binder, over the scope of its name and the
/// binders before it, then of each fact, over the scope of the tree.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RowJoin {
    pub branch: u32,
    pub level: u32,
    pub names: Array<Token>,
    pub carried: Array<u32>,
    pub holes: Array<Hole>,
    pub facts: u32,
}

/// The join points of the bodies `shared`, bound in that order where `at`
/// stands, the `match` whose motive is `motive` written under them
/// (`language/syntax.md`, Rows): each a function of the names of its row,
/// each of a type hole its calls decide, of each value used once around
/// it that its body names, and of each fact it has on each path, found at
/// each call (`= _`), to the type of the `match` (its hole's, or its
/// motive where its hole has no type), its body checked once with its
/// names as variables. The type and the function of each,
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
        let bodies = Array::of([one.body], world);
        let carried = carried_by(at, (bodies, one.names), world).await?;
        // The type of each binder, a hole its calls decide, under the
        // binders before it.
        let written_binders = one.names.len() + carried.len();
        let count = written_binders + one.facts.len();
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
            let depth = level + position as u32;
            // A fact's type is told where the tree stands; it is found at
            // each call, `= _`.
            let (hole, type_, default) = match position.checked_sub(written_binders) {
                Some(fact) => {
                    let hole = one.facts.read(world)[fact];
                    let type_ = rebound(at, hole, (depth, outer, |level| level), world)?;
                    (hole, type_, Default::Found)
                }
                None => {
                    let made = (inside, TypeOfHole::None);
                    let hole = crate::holes::made(acting, unwritten, made, world).await?;
                    let type_ = rebound(at, hole, (depth, depth, |level| level), world)?;
                    (hole, type_, Default::Written)
                }
            };
            let value = value_at(checker.asked_at(inside, type_), type_, checker).await?;
            let (name, mark) = match position.checked_sub(one.names.len()) {
                None => (Some(one.names.read(world)[position]), None),
                Some(carried_at) if carried_at < carried.len() => {
                    let local = carried.read(world)[carried_at];
                    (
                        world.locals(at.locals)[local as usize].name(),
                        checker.scope_mark(at.scope, local),
                    )
                }
                Some(_) => (None, None),
            };
            inside = checker.scope_bound(inside, value, mark);
            holes = holes.with(hole, world);
            binders = binders.with(
                Binder {
                    type_,
                    name: name.map(|name| written.name(at.statement.token_text(name))),
                    mark,
                    constant: false,
                    default,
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
            let written_at = match position < written_binders {
                true => level + position as u32,
                false => outer,
            };
            let type_ = rebound(at, hole, (depth, written_at, standing), world)?;
            let value = value_at(checker.asked_at(inside, type_), type_, checker).await?;
            inside = checker.scope_bound(inside, value, binder.mark);
            let token = match position.checked_sub(one.names.len()) {
                None => Some(one.names.read(world)[position]),
                Some(carried_at) if carried_at < carried.len() => {
                    let local = carried.read(world)[carried_at];
                    world.locals(at.locals)[local as usize].name()
                }
                Some(_) => None,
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
                facts: one.facts.len() as u32,
            },
            world,
        );
        scope = joined_scope;
        locals = joined_locals;
    }
    Ok((statements, joins, scope, locals))
}

/// The values used once around `at` that `bodies` name, but `names`, which
/// its row binds: the levels of the variables of its scope whose name a
/// name of the body writes, the innermost of each name, of a type held
/// once where code runs. A join point is code of the function around it,
/// which reads all but these (`luminus_checker`, `uses.rs`, Captures), so
/// it is handed them. O(the nodes of the body and the variables of the
/// scope), and a question of the class of each named.
#[waits]
pub(crate) fn carried_by<'w, 'b>(
    at: At<'b>,
    (bodies, names): (Array<Node>, Array<Token>),
    world: &'w Elaborating<'b>,
) -> Result<Array<u32>, Refusal> {
    let statement = at.statement;
    let locals = world.locals(at.locals);
    let found = {
        let mut texts: Vec<&str> = Vec::new();
        let mut work = bodies.read(world).to_vec();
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

/// The variables of the scope of `at` that `part`, a node of its
/// statement, writes, by their names: each written by a write in it, the
/// innermost of its name, in the order of the scope, with its level and
/// its type hole. A variable whose type is no hole is counted apart.
/// O(the nodes of the part and the variables of the scope).
pub(crate) fn written_in(
    at: At<'_>,
    part: Node,
    world: &Elaborating<'_>,
) -> Result<Array<(Token, u32, Hole)>, Refusal> {
    let statement = at.statement;
    let texts = written_texts(statement, part);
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

/// Whether the variable of `level` among `locals` is a key.
pub(crate) fn key_at(locals: &[Local], level: u32) -> bool {
    matches!(locals[level as usize], Local::Value { key: true, .. })
}

/// The names a write in `part` writes. O(the nodes of the part).
fn written_texts<'b>(statement: Statement<'b>, part: Node) -> Vec<&'b str> {
    let mut texts = Vec::new();
    let mut work = vec![part];
    while let Some(node) = work.pop() {
        if let luminus_syntax::StatementForm::Write { name, .. } = statement.statement(node) {
            texts.push(statement.token_text(name));
        }
        work.extend(statement.children(node));
    }
    texts
}

/// The current value of each of the names `written` where `depth`
/// variables stand, in the scope of `at`: the innermost variable of its
/// name.
pub(crate) fn current_values(
    at: At<'_>,
    depth: u32,
    written: &[Token],
    world: &Elaborating<'_>,
) -> Result<Vec<Term>, Refusal> {
    let growing = world.world.growing();
    let locals = world.locals(at.locals);
    let mut values = Vec::with_capacity(written.len());
    for &name in written {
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

/// What an end `at` of a part whose value goes on as `to` says writes,
/// `value` its value where `to` takes one: the value, or the call of its
/// label with the current values of the names it hands on and the value.
pub(crate) fn ended(
    at: At<'_>,
    to: crate::holes::To,
    value: Option<Term>,
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let growing = world.world.growing();
    let depth = world.locals(at.locals).len() as u32;
    let malformed = || at.fault(world, Wrong::Malformed);
    match to {
        crate::holes::To::Value => value.ok_or_else(malformed),
        crate::holes::To::Label { level, written, .. } => {
            let callee = growing
                .variable(depth, depth - 1 - level)
                .map_err(|_| malformed())?;
            let mut arguments = current_values(at, depth, world.written.get(written), world)?;
            arguments.extend(value);
            Ok(growing.application(callee, &arguments))
        }
    }
}

/// Whether the statement `item` of a block is the entry of a label
/// (`labelled`), its value `value`, at the names `locals`: a `loop`, or a
/// block or a `match` that writes a variable of `locals` or holds a jump
/// of a loop of them. O(the nodes of the value).
pub(crate) fn labels(statement: Statement<'_>, value: Node, locals: &[Local]) -> bool {
    match statement.kind(value) {
        NodeKind::Loop => true,
        NodeKind::Match | NodeKind::Block => {
            let named = |text: &str| {
                locals
                    .iter()
                    .rev()
                    .find(|local| {
                        local
                            .name()
                            .is_some_and(|name| statement.token_text(name) == text)
                    })
                    .copied()
            };
            let texts = written_texts(statement, value);
            if texts
                .iter()
                .any(|&text| matches!(named(text), Some(Local::Value { .. })))
            {
                return true;
            }
            let mut work = vec![value];
            while let Some(node) = work.pop() {
                if let luminus_syntax::Expression::Operand { primary, .. } =
                    statement.expression(node)
                    && statement.kind(primary) == NodeKind::Name
                    && matches!(named(statement.node_text(primary)),
                        Some(Local::Join { node, .. }) if statement.kind(node) == NodeKind::Loop)
                {
                    return true;
                }
                work.extend(statement.children(node));
            }
            false
        }
        _ => false,
    }
}

/// A statement that is the entry of a label: the node of its value, and
/// how it binds the value where it binds it.
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub value: Node,
    pub kept: Option<Kept>,
}

/// How a statement binds its value: the name it gives it where it gives
/// one, the type hole of the value over the scope before the statement,
/// and its mark and whether it is a key.
#[derive(Clone, Copy)]
pub(crate) struct Kept {
    pub name: Option<Token>,
    pub type_: Hole,
    pub mark: Option<luminus_terms::Class>,
    pub constant: bool,
}

/// The label of a statement of the block of `at` (`language/values.md`,
/// `loop`, The translation; `language/syntax.md`, Blocks): a join point
/// bound in front of the statement whose body is the rest of the block,
/// a function of the variables the statement's value writes and of the
/// values used once the rest names, each at the type of the variable it
/// stands for read over the others before it, and of the value where the
/// statement binds it, at `scope` with the names `locals`. The value is the entry, read with its
/// ends as ends (`Reading::End`), each a call of the label with the
/// current values of those variables and its value, beside the jumps of
/// the loop around it. `rest` are the nodes after the statement. The
/// label's type and its entry, how many parameters it has, their names,
/// and the scope and the names of the rest, under them.
#[waits]
pub(crate) fn labelled<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (entry, rest): (Entry, Array<Node>),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(Term, Term, u32, Array<Option<Token>>, Scope, Locals), Refusal> {
    let checker = &world.world;
    let growing = checker.growing();
    let here = At {
        scope,
        locals,
        ..at
    };
    let outer = world.locals(locals).len() as u32;
    // What it hands on: the variables the value writes and the values
    // used once the rest names, in the order of the scope.
    let written = written_in(here, entry.value, world)?;
    let names = Array::of(written.read(world).iter().map(|&(name, _, _)| name), world);
    let carried = carried_by(here, (rest, names), world).await?;
    let handed = {
        let mut handed: Vec<(Token, u32, Hole)> = written.read(world).to_vec();
        for &level in carried.read(world) {
            let local = world.locals(locals)[level as usize];
            let (
                Some(name),
                Local::Value {
                    type_: Some(hole), ..
                },
            ) = (local.name(), local)
            else {
                let wrong = Wrong::Unwritten("a written variable of no type hole");
                return Err(here.fault(world, wrong));
            };
            handed.push((name, level, hole));
        }
        handed.sort_by_key(|&(_, level, _)| level);
        Array::of(handed, world)
    };
    // Each type is mentioned again under a renaming, by a hole made where
    // the entry stands: a write inside the entry renames it too.
    let at_entry = Some(crate::holes::place_of(at.index, entry.value));
    let mut renamed = Array::new();
    for index in indices(0..handed.len()) {
        let (name, level, hole) = handed.read(world)[index];
        let hole = crate::holes::renamable_at(acting, (hole, at_entry), world).await?;
        renamed = renamed.with((name, level, hole), world);
    }
    let handed = renamed;
    let count = handed.len() as u32;
    let kept = match entry.kept {
        Some(kept) => {
            let type_ = crate::holes::renamable_at(acting, (kept.type_, at_entry), world).await?;
            Some(Kept { type_, ..kept })
        }
        None => None,
    };
    let parameters_count = count + u32::from(kept.is_some());
    // A variable handed on stands, among binders from `first`, at its
    // place; any other at its own level.
    let standing = move |first: u32, world: &Elaborating<'_>| {
        let levels: Vec<u32> = handed.read(world).iter().map(|&(_, l, _)| l).collect();
        move |level: u32| {
            levels
                .iter()
                .position(|&handed| handed == level)
                .map_or(level, |place| first + place as u32)
        }
    };
    // The binders, from `first`: each variable handed on, then the value
    // where the statement binds it.
    let telescope = move |first: u32, world: &Elaborating<'b>| -> Result<Vec<Binder>, Refusal> {
        let mut binders = Vec::with_capacity(count as usize + 1);
        for (place, &(token, level, hole)) in handed.read(world).iter().enumerate() {
            let depth = first + place as u32;
            let type_ = rebound(here, hole, (depth, level, standing(first, world)), world)?;
            binders.push(Binder {
                type_,
                name: Some(growing.name(at.statement.token_text(token))),
                mark: checker.scope_mark(scope, level),
                constant: key_at(world.locals(locals), level),
                default: Default::Written,
            });
        }
        if let Some(kept) = kept {
            let type_ = rebound(
                here,
                kept.type_,
                (first + count, outer, standing(first, world)),
                world,
            )?;
            binders.push(Binder {
                type_,
                name: kept
                    .name
                    .map(|name| growing.name(at.statement.token_text(name))),
                mark: kept.mark,
                constant: kept.constant,
                default: Default::Written,
            });
        }
        Ok(binders)
    };
    // Its type: the binders to the type of the block, which the rest has.
    let Some(block_type) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let result = {
        let depth = outer + parameters_count;
        let written_at = world.locals(at.locals).len() as u32;
        rebound(here, block_type, (depth, written_at, |level| level), world)?
    };
    let label_type = growing.function_type(Kind::Runs, &telescope(outer, world)?, result);
    let label_value = value_at(checker.asked_at(scope, label_type), label_type, checker).await?;
    let named = checker.scope_bound(scope, label_value, None);
    let named_locals = world.locals_then(
        locals,
        &[Local::Join {
            node: entry.value,
            name: None,
        }],
    );
    // The entry, its ends calls of the label.
    let to = crate::holes::To::Label {
        level: outer,
        written: world.written.intern(
            handed
                .read(world)
                .iter()
                .map(|&(name, _, _)| name)
                .collect(),
        ),
        value: kept.is_some(),
    };
    let looping = at
        .reading
        .ends()
        .and_then(|ends| world.ends.get(ends).looping);
    let ends = world.ends.intern(crate::holes::Ends { to, looping });
    let (_, entry_term) = part(
        (at, acting),
        (entry.value, Reading::End(ends)),
        (named, named_locals, TypeOfHole::Made),
        world,
    )
    .await?;
    // The rest, under the parameters: each a variable of its name again,
    // with a type hole of its own a write after reads.
    let (mut inside, mut inside_locals) = (named, named_locals);
    let mut tokens = Array::new();
    let parameters = Array::of(telescope(outer + 1, world)?, world);
    let of = crate::holes::Stands::Node {
        statement: at.index,
        node: entry.value,
        reading: Reading::End(ends),
        locals,
    };
    let place = crate::holes::place_of(at.index, entry.value);
    for place_of in indices(0..parameters.len()) {
        let binder = parameters.read(world)[place_of];
        let own = crate::holes::told(acting, (of, place), (inside, binder.type_), world).await?;
        let type_value = value_at(
            checker.asked_at(inside, binder.type_),
            binder.type_,
            checker,
        )
        .await?;
        inside = checker.scope_bound(inside, type_value, binder.mark);
        let token = match handed.read(world).get(place_of) {
            Some(&(token, _, _)) => Some(token),
            None => kept.and_then(|kept| kept.name),
        };
        inside_locals = world.locals_then(
            inside_locals,
            &[Local::Value {
                name: token,
                type_: Some(own),
                key: binder.constant,
                value: None,
            }],
        );
        tokens = tokens.with(token, world);
    }
    Ok((
        label_type,
        entry_term,
        parameters_count,
        tokens,
        inside,
        inside_locals,
    ))
}
