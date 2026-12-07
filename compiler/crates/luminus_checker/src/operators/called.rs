//! **A function of an operation.** A call of `Less`, `minimum` or another
//! function of an operation whose entries are its two operands alone is
//! read as its operator is, and is the operation at the number of its operands
//! (`operation_called`): `Less(i, count)` is `i < count`, and
//! `minimum(a, b)` at an integer type is the instruction, with its
//! equation. At a type the table gives no instance, it is the call of the
//! function, its instance given or filled at the end of its statement.
//! Standing unapplied, the name is the operation too (`names.rs`,
//! `unapplied`).
//!
//! The operation each instance at a number of the language gives is read
//! once, as the block begins (`read_number_operations`).
//!
//! Time: one lookup of the table for each call; O(the numbers of the
//! language) as the block begins.

use crate::calls::written::call_written;
use crate::operators::comparisons::comparison;
use crate::operators::operation::{Read, arithmetic};
use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::operations::{Domain, Spelling};
use luminus_checker_unification::operands::Operand;
use luminus_names::operations::Held;
use luminus_rules::Typed;

/// The function of an operation called on its two operands where the
/// table gives their type no instance of its trait: a call as any
/// other, its instance binder left out, given by its default or filled
/// at the end of the statement (`luminus_checker_unification`, `unify.rs`, the stage of instances).
pub(super) fn function_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    left: Operand,
    right: Operand,
) -> Stopping<Typed> {
    let function = luminus_checker_state::resolve::member(&mut check.checker, block, member)?;
    call_written(
        check,
        node,
        function,
        vec![(Some("a"), left), (Some("b"), right)],
    )
}

/// A call of the function of an operation of the prelude, `Less(i,
/// count)` or `minimum(a = x, b = y)`, whose entries are its two
/// operands alone, by position or by the names `a` and `b`: it is the
/// operation, read as its operator is, and so the definition the table
/// gives at the number of its operands (`language/tokens.md`, A function
/// of a trait). None where the call gives anything else, an instance by
/// name among it: it is then a call as any other.
pub(crate) fn operation_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    entries: luminus_abstract_syntax::Children<'s>,
    read: Read,
) -> Stopping<Option<Typed>> {
    let statement = check.checker.here.statement();
    let entries: Vec<Node> = entries.collect();
    let [first, second] = entries[..] else {
        return Ok(None);
    };
    let mut operands = [None, None];
    for (position, entry) in [first, second].into_iter().enumerate() {
        let form = statement.entry(entry);
        let place = match form.name.map(|name| statement.text(name)) {
            None => position,
            Some("a") => 0,
            Some("b") => 1,
            Some(_) => return Ok(None),
        };
        if operands[place].replace(form.value).is_some() {
            return Ok(None);
        }
    }
    let [Some(left), Some(right)] = operands else {
        return Ok(None);
    };
    let Some(operation) = luminus_checker_state::operations::operation_of_member(
        &mut check.checker.members,
        block,
        member,
    ) else {
        return Ok(None);
    };
    let spelling = Spelling::Function(block, member);
    let (left, right) = (Operand::Node(left), Operand::Node(right));
    let typed = match operation.relation() {
        Some(relation) => comparison(check, node, relation, spelling, left, right, true)?,
        None => {
            let whole = read == Read::Whole;
            arithmetic(
                check,
                node,
                operation,
                spelling,
                [left, right],
                None,
                whole,
                false,
            )?
        }
    };
    Ok(Some(typed))
}

/// Reads, as the block begins, the operation the instance at each number
/// of the language holds that neither its file nor a module below read,
/// for the table of the run (`luminus_names`, `operations.rs`), which a
/// message writes as its operator: so what a message says reads no more
/// than what the block stands on. One that gives a tuple, an operation
/// of the machine, is no operator. A few lookups, for the operations the
/// run has not read.
// tidy(drops_error): an operation of a number not read yet is read again by the next block, which
// may stand on the instance
pub(crate) fn read_number_operations(check: &mut Searching<'_, '_>) {
    const DOMAINS: [Domain; 6] = [
        Domain::Natural,
        Domain::Integer,
        Domain::Machine,
        Domain::Part,
        Domain::Rational,
        Domain::Float,
    ];
    for domain in DOMAINS {
        for (_, _, what) in luminus_names::operations::HELD {
            let Held::Operation(operation) = what else {
                continue;
            };
            let role = domain.former();
            if check.checker.members.number_known(role, operation) {
                continue;
            }
            // None held yet is read again by the next block, which may
            // stand on the instance.
            let Ok(Some((block, member))) =
                luminus_checker_goals::decisions::domain_held(check, domain, what)
            else {
                continue;
            };
            let held = match luminus_checker_goals::decisions::gives_tuple(check, block, member) {
                Ok(false) => Some((std::sync::Arc::clone(block), member)),
                _ => None,
            };
            check.checker.members.number_read((role, operation, held));
        }
    }
}
