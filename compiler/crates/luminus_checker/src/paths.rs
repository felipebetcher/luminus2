//! Where a path ends (`language/syntax.md`, Blocks, Where paths meet;
//! `language/memory.md`, A local with an address; `language/values.md`,
//! `loop`; `language/tokens.md`, `Frozen`).
//!
//! A path ends at the `}` of its block, at an end of a part in work
//! around it (the block of a loop's body, of a branch, of a part that
//! writes), by a call or a `break` of a loop, and by a branch after
//! `else` that gives the value of the block around it. A branch whose
//! value is a block or a `match` hands its end on to it, and a `match`
//! with no branch, or a value of a type no constructor of which can be
//! built, ends a path where nothing is given (the count's
//! `never_returns`, which excuses what such a path leaves). Each way
//! that gives a value goes through `leave`, and its value through
//! `closed`, the one end of a path, which does three things in this
//! order:
//!
//! - it makes the value: named as a statement with no name where
//!   anything stands between the value and where it is given, so a cell
//!   the value reads is still there; otherwise the part as walked;
//! - it closes the scope since the depth the path leaves to (`close`):
//!   each access a `Frozen` thawed there is frozen again and each cell
//!   bound there ends, the last first, and a path out of the body of
//!   `main` leaves what `main` may leave;
//! - it hands the value, `Closed`, to whatever gives it where the path
//!   goes.
//!
//! `Closed` is made here alone, and every giver of the value of a path
//! (`writes::exit`, `meetings`, `loops::jumped`, the value of a block)
//! takes one: so a way out that does not close what it leaves cannot be
//! written. The end of a statement closes what lives for that statement
//! by the same `close`, so a thaw or a cell of a statement ends at the
//! end of its statement on the path that goes on, and on every path that
//! leaves before it, the same way. What each way leaves to is read in
//! one place (`Way::depth`).
//!
//! The entries of a call of a loop are walked after the scope closes:
//! they are invariants, erased, and what they say is said of the next
//! turn, where a local of the body is no more.
//!
//! Time: O(the binders since the depth left) beside the walks of the
//! value, of each freeze and of each end of a cell.

use luminus_diagnostics::{Code, Message};
use luminus_reduced::{Expression, Node};
use luminus_rules::{Expected, Fresh, Local, Typed, Value};

use crate::layer::Walking;
use luminus_checker_state::checker::Stopping;

/// What a path leaves where it gives its value.
#[derive(Clone, Copy)]
pub(crate) enum Leaves {
    /// The block it ends, whose scope began at the depth: what it bound
    /// is no more after it.
    Block(usize),
    /// The block around a branch after `else`, whose scope began at the
    /// depth, and the part in work it ends: the branch gives that block's
    /// value, so its scope closes on this path and stays open on the
    /// others, and it ends what the block ends.
    Around((usize, Option<usize>)),
}

/// Where a path goes, and so how deep the scope it leaves began.
enum Way<'s> {
    /// A call or a `break` of a loop in work.
    Jump(crate::loops::Jump<'s>),
    /// An end of a part in work, by the place of its frame
    /// (`luminus_checker_state`, `context.rs`).
    End(usize),
    /// The value of what it leaves.
    Value(Leaves),
}

impl Way<'_> {
    /// How deep the scope was where what the path leaves began: what was
    /// bound since closes on the path.
    fn depth(&self, check: &Walking<'_>) -> usize {
        match self {
            Way::Jump(jump) if jump.breaks => check
                .frames
                .get::<crate::writes::Ends>(
                    check.frames.get::<crate::loops::InWork>(jump.of).ends(),
                )
                .depth(),
            Way::Jump(jump) => check.frames.get::<crate::loops::InWork>(jump.of).depth(),
            Way::End(ends) => check.frames.get::<crate::writes::Ends>(*ends).depth(),
            Way::Value(Leaves::Block(depth) | Leaves::Around((depth, _))) => *depth,
        }
    }

    /// Whether what the scope since the depth holds is no more after the
    /// path: the `}` of a block is its one way on, and any other way
    /// leaves where other paths go on.
    fn closing(&self) -> Closing {
        match self {
            Way::Value(Leaves::Block(_)) => Closing::Block,
            Way::Jump(_) | Way::End(_) | Way::Value(_) => Closing::Exit,
        }
    }
}

/// The value of a path that leaves a block: `node` is where it stands,
/// `value` what it gives, `leaves` what it leaves where it gives it as
/// its own value, and `expected` the type asked of that value, by which
/// an end of a part in work is told.
pub(crate) fn leave<'s>(
    check: &mut Walking<'s>,
    node: Node,
    value: Option<Node>,
    leaves: Leaves,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    // A branch after `else` ends what the block around it ends.
    let ends = match leaves {
        Leaves::Block(_) => crate::writes::ends_at(check, node),
        Leaves::Around((_, ends)) => ends,
    };
    let way = match value.and_then(|value| crate::loops::jump(check, value)) {
        Some(jump) => Way::Jump(jump),
        None => match (ends, expected) {
            (Some(ends), Some(_)) => Way::End(ends),
            _ => Way::Value(leaves),
        },
    };
    let end = End {
        node,
        depth: way.depth(check),
        closing: way.closing(),
    };
    match way {
        Way::Jump(jump) => {
            // A `break` gives its value as an end of the part the loop
            // gives the result of; a call jumps with the current values.
            // What the scope's end refuses is said at the jump.
            let broken_value = match jump.breaks {
                true => crate::loops::break_value(check, node, jump)?,
                false => None,
            };
            let at_jump = End {
                node: value.unwrap_or(node),
                ..end
            };
            let closed = closed(check, at_jump, broken_value, |check, _| match jump.breaks {
                true => {
                    let asked = check
                        .frames
                        .get::<crate::writes::Ends>(
                            check.frames.get::<crate::loops::InWork>(jump.of).ends(),
                        )
                        .value();
                    broken(check, broken_value, asked)
                }
                false => Ok(Given::Nothing),
            })?;
            let Some(expected) = expected else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let at = ends.ok_or(luminus_rules::Wrong::malformed())?;
            crate::loops::jumped(check, node, jump, at, closed, expected)
        }
        Way::End(ends) => {
            let Some(expected) = expected else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            // A part that ends the block ends the part in work at its own
            // ends, which leave what this one does and more: this is no
            // end yet.
            if let Some(value) = value
                && hands_on(check, value)
            {
                crate::writes::hand_on(check, value, ends);
                return crate::expression::check_against(check, value, expected);
            }
            if check
                .frames
                .get::<crate::writes::Ends>(ends)
                .meeting()
                .is_some()
            {
                return crate::meetings::end(check, end, (ends, value), expected);
            }
            let asked = check.frames.get::<crate::writes::Ends>(ends).value();
            let closed = closed(check, end, value, |check, _| {
                name(check, value, Some(asked))
            })?;
            crate::writes::exit(check, node, ends, closed, expected)
        }
        Way::Value(_) => valued(check, end, value, expected),
    }
}

/// Where a path ends: the node its end is said at, the depth of the scope
/// it leaves, and what becomes of what that scope holds.
#[derive(Clone, Copy)]
pub(crate) struct End {
    pub(crate) node: Node,
    pub(crate) depth: usize,
    closing: Closing,
}

/// What a path gives where it closed: its value named, the part as
/// walked, or none, whose value the giver makes where it gives it, as a
/// block with no value is made (`statements::block_value`).
pub(crate) enum Given {
    Named(Local),
    Part(Typed),
    Nothing,
}

/// A path that closed what the scope it leaves holds, and what it gives.
/// Only `closed` makes one, so each giver of the value of a path takes
/// it from there.
pub(crate) struct Closed {
    given: Given,
}

impl Closed {
    /// What the path gives.
    pub(crate) fn given(self) -> Given {
        self.given
    }
}

/// The one end of a path: its value made by `made`, then what the scope
/// since `end.depth` holds closed (`close`). `made` is told whether
/// anything stands between the value and where it is given: then it
/// names the value, so the value is made before the scope closes.
/// Otherwise the scope holds nothing to close, and a value left as the
/// part as walked leaves nothing to close either: a call in it that is
/// no term is a statement in front of it, which freezes again what a
/// `Frozen` thawed for it (`front.rs`).
pub(crate) fn closed<'s>(
    check: &mut Walking<'s>,
    end: End,
    value: Option<Node>,
    made: impl FnOnce(&mut Walking<'s>, bool) -> Stopping<Given>,
) -> Stopping<Closed> {
    let closing = closes_anything(check, end.depth)
        || value.is_some_and(|value| crate::places::indexes(check, value));
    let given = made(check, closing)?;
    if !matches!(given, Given::Part(_)) {
        close(check, end.node, end.depth, end.closing)?;
    }
    Ok(Closed { given })
}

/// What becomes of what a close ends.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Closing {
    /// A statement ends: what lives for it alone, each access a `Frozen`
    /// thawed and each cell of a value in no place bound since, which is
    /// no more after it.
    Statement,
    /// The `}` of a block: all that was bound since, which is no more
    /// after it.
    Block,
    /// A way out where other paths go on: all that was bound since, which
    /// stays for them.
    Exit,
}

/// Whether a close of the scope since `depth` would end anything: an
/// access thawed, a cell, or what `main` leaves.
fn closes_anything(check: &Walking<'_>, depth: usize) -> bool {
    crate::root_module::leaves_main(check, depth)
        || check.state.scope()[depth.min(check.state.scope().len())..]
            .iter()
            .any(|entry| ending(check, entry.local).is_some())
}

/// What a local of the scope ends as where its scope closes.
#[derive(Clone, Copy)]
enum Ending {
    /// An access a `Frozen` thawed, frozen again.
    Thawed(luminus_checker_tokens::Thawed),
    /// A cell, ended.
    Cell(crate::cells::Cell),
}

impl Ending {
    /// Whether it lives for its statement alone.
    fn of_statement(self) -> bool {
        match self {
            Ending::Thawed(_) => true,
            Ending::Cell(cell) => cell.of_statement,
        }
    }
}

fn ending(check: &Walking<'_>, local: Value) -> Option<Ending> {
    let Value::Local(local) = local else {
        return None;
    };
    match check.thawed(local) {
        Some(thawed) => Some(Ending::Thawed(thawed)),
        None => crate::cells::cell_of(check, local).map(Ending::Cell),
    }
}

/// Closes the scope since `depth`, the last bound first, each a statement
/// of the block in work: an access a `Frozen` thawed is frozen again
/// (`refreezing.rs`), a cell ends (`cells.rs`, `end`), and, but where a
/// statement ends, a path out of the body of `main` leaves what `main`
/// may leave (`root_module.rs`, `left`). A thaw or a cell of a statement
/// bound while a block with no statement of its own is walked
/// (`Writing::lent`) is that block's, on its one path: where the block
/// ends it is no more, and its statement does not close it again. O(the
/// binders since `depth`).
pub(crate) fn close<'s>(
    check: &mut Walking<'s>,
    node: Node,
    depth: usize,
    closing: Closing,
) -> Stopping<()> {
    let lent = match check
        .token_frames()
        .last::<luminus_checker_tokens::in_front::Front>()
    {
        Some(luminus_checker_tokens::in_front::Front::Writing(writing)) => writing.lent,
        Some(luminus_checker_tokens::in_front::Front::Body(_, _, _, lent)) => *lent,
        _ => false,
    };
    let ends: Vec<(Local, Ending)> = check.state.scope()[depth.min(check.state.scope().len())..]
        .iter()
        .rev()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => ending(check, entry.local).map(|ending| (local, ending)),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        })
        .filter(|(_, ending)| closing != Closing::Statement || ending.of_statement())
        .collect();
    for (local, ending) in ends {
        match ending {
            Ending::Thawed(thawed) => {
                let mut walk = move |check: &mut Walking<'s>| {
                    crate::refreezing::frozen_again(check, node, thawed.address, thawed.former)
                };
                crate::ends::settled(check, |check| {
                    crate::statements::bind_walked(check, node, &mut walk)
                })?;
            }
            Ending::Cell(cell) => crate::cells::end(check, node, local, cell)?,
        }
        let gone = match closing {
            Closing::Statement | Closing::Block => true,
            Closing::Exit => lent && ending.of_statement(),
        };
        if gone {
            match ending {
                Ending::Thawed(_) => check.frozen_again(local),
                Ending::Cell(_) => crate::cells::ended(check, local),
            }
        }
    }
    if closing != Closing::Statement && crate::root_module::leaves_main(check, depth) {
        crate::root_module::left(check, node)?;
    }
    Ok(())
}

/// Freezes again, in front of the statement in work, each access a
/// `Frozen` thawed since the scope stood at `depth`: where what took it
/// was just bound in front, a read or a call that is no term, which is
/// a statement of its own, so a call through a fact is whole wherever it
/// stands. Each is no more after. O(the binders since `depth`).
pub(crate) fn frozen_in_front(check: &mut Walking<'_>, node: Node, depth: usize) -> Stopping<()> {
    let thawed: Vec<(Local, luminus_checker_tokens::Thawed)> = check.state.scope()
        [depth.min(check.state.scope().len())..]
        .iter()
        .rev()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => check.thawed(local).map(|thawed| (local, thawed)),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        })
        .collect();
    for (local, thawed) in thawed {
        let began = check.began();
        let call = crate::refreezing::frozen_again(check, node, thawed.address, thawed.former)?;
        if luminus_checker_tokens::in_front::bound_local(check, node, began, call)?.is_none() {
            return Err(luminus_rules::Wrong::malformed().into());
        }
        check.frozen_again(local);
    }
    Ok(())
}

/// The value of a path that gives the value of what it leaves, named
/// where the scope it leaves closes after it.
///
/// The end of a body is a meeting of one path: where a token would be
/// left there and the hypotheses contradict, no value reaches it, and the
/// path ends there with what it holds (`language/tokens.md`, Where the
/// hypotheses contradict): a statement of `Empty` the contradiction
/// decides stands before the end (`statements::contradiction_bound`).
fn valued(
    check: &mut Walking<'_>,
    end: End,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let node = end.node;
    let closed = closed(check, end, value, |check, closing| match closing {
        true => name(check, value, expected.map(|expected| expected.type_())),
        false => crate::statements::block_value(check, node, value, expected).map(Given::Part),
    })?;
    let typed = match closed.given() {
        Given::Named(local) => check.variable(Fresh::NEW, local)?,
        Given::Part(typed) => typed,
        Given::Nothing => crate::statements::block_value(check, node, None, expected)?,
    };
    if check.statement_walk.body() == Some(node)
        && !check.is_unreached()
        && luminus_checker_asking::unify::never_built_here(check)?.is_none()
        && !luminus_checker_asking::unify::live_held(check)?.is_empty()
        && luminus_checker_tokens::contradicts_where_paths_meet(check, node)?
    {
        crate::statements::contradiction_bound(check, node)?;
    }
    Ok(typed)
}

/// Whether a value is a part whose own ends end the part in work it
/// stands at the end of: a block, a `match`, and a loop that jumps to a
/// loop around it, whose exits stand where its jumps do. Any other loop
/// is a value there, so that what it leaves of the block around it ends
/// after it.
fn hands_on(check: &Walking<'_>, value: Node) -> bool {
    match check.state.statement().expression(value) {
        Expression::Block { .. } | Expression::Match { .. } => true,
        Expression::Loop { body, .. } => crate::loops::calls_a_loop(check, body),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Operation { .. }
        | Expression::Error => false,
    }
}

/// The value of `name.break(value)` named, at the type of the loop's
/// value: where that is the `Unit` of a loop that gives none, a value
/// that is no `Unit` is LUS2027, as a block's is (`statements.rs`,
/// `takes_its_type`).
fn broken(check: &mut Walking<'_>, value: Option<Node>, asked: Value) -> Stopping<Given> {
    let Some(node) = value else {
        return Ok(Given::Nothing);
    };
    if crate::statements::takes_its_type(check, node)
        || crate::statements::unit_where_known(check, asked)? != Some(true)
    {
        return name(check, value, Some(asked));
    }
    let named = name(check, value, None)?;
    if let Given::Named(local) = named
        && let type_ = check.local_type(local)
        && crate::statements::unit_where_known(check, type_)? == Some(false)
    {
        return Err(check.state.error_found_by(
            Code::BlockHasValue,
            "values.md#loop",
            luminus_checker_state::checker::node(node),
            Message::new("this loop gives no value: leave it with `name.break()`"),
        ));
    }
    Ok(named)
}

/// The value of a path as a statement with no name, of the type asked
/// where one is: its name. Nothing where the path gives no value.
fn name(check: &mut Walking<'_>, value: Option<Node>, type_: Option<Value>) -> Stopping<Given> {
    let Some(value) = value else {
        return Ok(Given::Nothing);
    };
    // What the value's statement leaves open is answered before the
    // scope it reads closes.
    let named = crate::ends::settled(check, |check| {
        crate::statements::bind_unnamed(check, value, type_)
    })?;
    match named.walked() {
        Value::Local(local) => Ok(Given::Named(local)),
        Value::Sort(..)
        | Value::FunctionType(_)
        | Value::Function(_)
        | Value::Rigid(_)
        | Value::TupleType(_)
        | Value::Tuple(_)
        | Value::Constructed(_)
        | Value::Unknown(_)
        | Value::Neutral(_)
        | Value::Suspended(_)
        | Value::Over(_)
        | Value::Literal(_) => Err(luminus_rules::Wrong::malformed().into()),
    }
}
