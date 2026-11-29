//! Where a path leaves a block (`language/memory.md`, A local with an
//! address; `language/values.md`, `loop`; `language/syntax.md`, Blocks).
//!
//! A path leaves a block by its end, by an end of a part in work around
//! it, by a call or a `break` of a loop, and by a branch after `else`
//! that gives the value of the block around it. Each goes through
//! `leave`, which does three things in this order: it names the value,
//! where something stands between the value and where it is given; it
//! ends the cells bound since the depth the path leaves to, the last
//! first; and it gives the value where the path goes. So the value of a
//! path reads the cells of the blocks it leaves before they end, whatever
//! the way out, and the depth each way leaves to is read in one place
//! (`Way::depth`).
//!
//! The entries of a call of a loop are walked after the cells end: they
//! are invariants, erased, and what they say is said of the next turn,
//! where a local of the body is no more.
//!
//! Time: O(the binders since the depth left) beside the walks of the
//! value and of the ends of the cells.

use luminus_diagnostics::{Code, Message};
use luminus_rules::{Expected, Fresh, Typed, Value};
use luminus_syntax::{Expression, Node};

use crate::state::checker::Stopping;
use crate::walk::layer::Walking;

/// What a path leaves where it gives its value.
#[derive(Clone, Copy)]
pub(crate) enum Leaves {
    /// The block it ends, whose scope began at the depth: its cells are
    /// no cells after it.
    Block(usize),
    /// The block around a branch after `else`, whose scope began at the
    /// depth, and the part in work it ends: the branch gives that block's
    /// value, so its cells end on this path and stay cells on the others,
    /// and it ends what the block ends.
    Around((usize, Option<usize>)),
}

/// Where a path goes, and so how deep the scope it leaves began.
enum Way<'s> {
    /// A call or a `break` of a loop in work.
    Jump(crate::walk::loops::Jump<'s>),
    /// An end of a part in work, by the place of its frame
    /// (`state/context.rs`).
    End(usize),
    /// The value of what it leaves.
    Value(Leaves),
}

impl Way<'_> {
    /// How deep the scope was where what the path leaves began: a cell
    /// bound since ends on the path.
    fn depth(&self, check: &Walking<'_>) -> usize {
        let run = &check.below.state;
        match self {
            Way::Jump(jump) if jump.breaks => run
                .context()
                .get::<crate::walk::writes::Ends>(
                    run.context()
                        .get::<crate::walk::loops::InWork>(jump.of)
                        .ends(),
                )
                .depth(),
            Way::Jump(jump) => run
                .context()
                .get::<crate::walk::loops::InWork>(jump.of)
                .depth(),
            Way::End(ends) => run
                .context()
                .get::<crate::walk::writes::Ends>(*ends)
                .depth(),
            Way::Value(Leaves::Block(depth) | Leaves::Around((depth, _))) => *depth,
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
        Leaves::Block(_) => crate::walk::writes::ends_at(check, node),
        Leaves::Around((_, ends)) => ends,
    };
    let way = match value.and_then(|value| crate::walk::loops::jump(check, value)) {
        Some(jump) => Way::Jump(jump),
        None => match (ends, expected) {
            (Some(ends), Some(_)) => Way::End(ends),
            _ => Way::Value(leaves),
        },
    };
    let depth = way.depth(check);
    match way {
        Way::Jump(jump) => {
            // A `break` gives its value as an end of the part the loop
            // gives the result of; a call jumps with the current values.
            let named = match jump.breaks {
                true => {
                    let value = crate::walk::loops::break_value(check, node, jump)?;
                    let run = &check.below.state;
                    let asked = run
                        .context()
                        .get::<crate::walk::writes::Ends>(
                            run.context()
                                .get::<crate::walk::loops::InWork>(jump.of)
                                .ends(),
                        )
                        .value();
                    broken(check, value, asked)?
                }
                false => None,
            };
            crate::walk::cells::ended_at(check, node, depth, false)?;
            let Some(expected) = expected else {
                return Err(luminus_rules::Wrong::Malformed.into());
            };
            let at = ends.ok_or(luminus_rules::Wrong::Malformed)?;
            crate::walk::loops::jumped(check, node, jump, at, named, expected)
        }
        Way::End(ends) => {
            let Some(expected) = expected else {
                return Err(luminus_rules::Wrong::Malformed.into());
            };
            // A part that ends the block ends the part in work at its own
            // ends, which leave what this one does and more.
            if let Some(value) = value
                && hands_on(check, value)
            {
                crate::walk::writes::hand_on(check, value, ends);
                return crate::walk::expression::check_against(check, value, expected);
            }
            if check
                .state
                .context()
                .get::<crate::walk::writes::Ends>(ends)
                .meeting()
                .is_some()
            {
                return crate::walk::meetings::end(check, node, (ends, value), depth, expected);
            }
            let asked = check
                .state
                .context()
                .get::<crate::walk::writes::Ends>(ends)
                .value();
            let named = name(check, value, Some(asked))?;
            crate::walk::cells::ended_at(check, node, depth, false)?;
            crate::walk::writes::exit(check, node, ends, named, expected)
        }
        Way::Value(leaves) => valued(check, node, value, (leaves, depth), expected),
    }
}

/// The value of a path that gives the value of what it leaves, named
/// where the cells bound since `depth` end after it.
///
/// The end of a body is a meeting of one path: where a token would be
/// left there and the hypotheses contradict, no value reaches it, and the
/// path ends there with what it holds (`language/tokens.md`, Where the
/// hypotheses contradict): a statement of `Empty` the contradiction
/// decides stands before the end (`statements::contradiction_bound`).
fn valued(
    check: &mut Walking<'_>,
    node: Node,
    value: Option<Node>,
    (leaves, depth): (Leaves, usize),
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let typed = if !crate::walk::cells::ending(check, depth, value) {
        crate::walk::statements::block_value(check, node, value, expected)?
    } else {
        let named = name(check, value, expected.map(|expected| expected.type_()))?;
        match leaves {
            Leaves::Block(_) => crate::walk::cells::ended(check, node, depth)?,
            Leaves::Around(_) => {
                crate::walk::cells::ended_at(check, node, depth, false)?;
            }
        }
        match named {
            Some(local) => check.variable(Fresh::NEW, local)?,
            None => crate::walk::statements::block_value(check, node, None, expected)?,
        }
    };
    if check.of_statement.body == Some(node)
        && check.unreached == 0
        && crate::asking::unify::never_built_here(check)?.is_none()
        && !crate::asking::unify::live_held(check)?.is_empty()
        && crate::tokens::contradicts(check, node)?
    {
        crate::walk::statements::contradiction_bound(check, node)?;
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
        Expression::Loop { body, .. } => crate::walk::loops::calls_a_loop(check, body),
        _ => false,
    }
}

/// The value of a path as a statement with no name, of the type asked
/// where one is: the name. None where the path gives no value.
/// The value of `name.break(value)` named, at the type of the loop's
/// value: where that is the `Unit` of a loop that gives none, a value
/// that is no `Unit` is LUS2027, as a block's is (`walk/statements.rs`,
/// `takes_its_type`).
fn broken(
    check: &mut Walking<'_>,
    value: Option<Node>,
    asked: Value,
) -> Stopping<Option<luminus_rules::Local>> {
    let Some(node) = value else {
        return Ok(None);
    };
    if crate::walk::statements::takes_its_type(check, node)
        || !matches!(check.is_the_unit(asked), Ok(true))
    {
        return name(check, value, Some(asked));
    }
    let named = name(check, value, None)?;
    if let Some(local) = named
        && let type_ = check.local_type(local)
        && !matches!(check.is_the_unit(type_), Ok(true) | Err(_))
    {
        return Err(check.state.error_found_by(
            Code::BlockHasValue,
            "values.md#loop",
            crate::state::checker::node(node),
            Message::new("this loop gives no value: leave it with `name.break()`"),
        ));
    }
    Ok(named)
}

fn name(
    check: &mut Walking<'_>,
    value: Option<Node>,
    type_: Option<Value>,
) -> Stopping<Option<luminus_rules::Local>> {
    let Some(value) = value else {
        return Ok(None);
    };
    // What the value's statement leaves open is answered before a cell
    // it reads ends.
    let since = crate::asking::unify::Since::begin(check);
    let named = crate::walk::statements::bind_unnamed(check, value, type_)?;
    crate::walk::ends::settle_statement(check, since)?;
    match named {
        Value::Local(local) => Ok(Some(local)),
        _ => Err(luminus_rules::Wrong::Malformed.into()),
    }
}
