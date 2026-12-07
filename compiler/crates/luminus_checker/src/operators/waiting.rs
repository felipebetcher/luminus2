//! **An operand whose type waits.** Where no operand has a type known and
//! one has a type that waits on an unknown, the operator, of arithmetic
//! or a comparison, waits on it with its operands walked (`waits`,
//! `steps.rs`, `Step::Operate`) and is read once the type is known: the
//! type says which number or which instance the operation is, so it is
//! not defaulted before. Where the definition ends with it still open,
//! the operands are numbers, as literals are (`taken_up`). This is
//! Agda's instance constraint postponed on the meta that blocks its
//! target (`findInstance`, `TypeChecking/InstanceArguments.hs`), kept on
//! the unknown as any step that waits; Lean 4's `binop%` also leaves a
//! leaf of unknown type out of its maximal type (`hasUnknown`,
//! `Elab/Extra.lean`), but then elaborates and lets default instances
//! decide at the end, which here would read a type before it is known.
//!
//! Time: O(the operands) to find what one waits on, and the walk of the
//! operator once more from its operands when it is taken up.

use crate::operators::comparisons::compared;
use crate::operators::operation::arithmetic;
use crate::walk::root::Walking;
use luminus_checker_asking::operands::Operand;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_state::operations::Spelling;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::operations::{Operation, Relation};
use luminus_reduced::Node;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::Unknown;
use luminus_rules::{Typed, Value};

/// What an operator is that waits on the type of an operand, kept with
/// its operands walked (`steps.rs`, `Step::Operate`).
#[derive(Clone, Copy)]
pub(crate) enum Operated {
    /// An operator of arithmetic, with the type asked of it and whether a
    /// tuple pattern reads it whole.
    Arithmetic {
        operation: Operation,
        asked: Option<Value>,
        whole: bool,
    },
    /// A comparison, and whether it is a proposition.
    Comparison {
        relation: Relation,
        proposition: bool,
    },
}

/// The unknown an operand's type waits on, where no operand has a type
/// known: then the operator waits on it (`waits`), an equation as an
/// order and as arithmetic. The type says which number the operands are
/// of, or which former's instance is the operation, so it is read once
/// it is known, as no literal would give it one. None where an operand
/// has a type known, or none is walked.
pub(super) fn an_operand_waits(
    check: &mut Walking<'_>,
    operands: &[Operand; 2],
) -> Stopping<Option<Unknown>> {
    let mut waits = None;
    for operand in operands {
        match operand {
            Operand::Walked { part, .. } => {
                match check.checker.rules.converting().waits_on(part.type_())? {
                    Some(on) => waits = Some(on),
                    None => return Ok(None),
                }
            }
            Operand::Node(_)
            | Operand::LeftOut(_)
            | Operand::Value { .. }
            | Operand::Values { .. } => {}
        }
    }
    Ok(waits)
}

/// The unknown whether code runs where the walk stands waits on: the
/// type of the part the checker computes that a function around is
/// written in, where it is not known yet (`Check::code_runs_here`).
/// O(1).
pub(super) fn code_waits(check: &mut Walking<'_>) -> Stopping<Option<Unknown>> {
    match check.checker.rules.count_kept().position_here().beside() {
        Some(type_) => Ok(check.checker.rules.converting().waits_on(type_)?),
        None => Ok(None),
    }
}

/// An operator kept on the unknown `on` until it is solved, then taken
/// up from its operands walked (`taken_up`). Its type is found when it
/// is taken up, and met with what it stands in then, as where it is
/// walked at once.
pub(super) fn waits<'s>(
    check: &mut Walking<'s>,
    node: Node,
    spelling: Spelling<'s>,
    operated: Operated,
    operands: [Operand; 2],
    on: Unknown,
) -> Stopping<Typed> {
    let type_ = luminus_checker_tokens::checked::unknown_type(&mut check.tokens(), at_node(node))?;
    let expected = check.typing().as_expected(&type_)?;
    let step = crate::walk::steps::Step::Operate {
        node,
        spelling,
        operated,
        operands,
        expected,
    };
    crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node))
}

/// An operator that waited, taken up: walked from its operands as where
/// it was written. `forced` says its definition ends, where operands
/// whose type nothing gave are numbers.
pub(crate) fn taken_up<'s>(
    check: &mut Walking<'s>,
    node: Node,
    spelling: Spelling<'s>,
    operated: Operated,
    operands: [Operand; 2],
    forced: bool,
) -> Stopping<Typed> {
    match operated {
        Operated::Arithmetic {
            operation,
            asked,
            whole,
        } => arithmetic(
            check, node, operation, spelling, operands, asked, whole, forced,
        ),
        Operated::Comparison {
            relation,
            proposition,
        } => compared(
            check,
            node,
            relation,
            spelling,
            operands,
            proposition,
            forced,
        ),
    }
}
