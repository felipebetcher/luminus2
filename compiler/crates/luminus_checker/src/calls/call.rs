//! The rule of a call over the entries of the source (`call`), and where
//! the entries of the binders whose type is one binder the call leaves out
//! meet by the rule of numbers (`met_in_one_binder`). The entries of a
//! call, of a constructor, of a tuple, of a lambda and of a pattern are
//! read in one place (`entries.rs`), and a binder they leave out is an
//! unknown that the end of its statement fills (`luminus_checker_asking`,
//! `unify.rs`).
//!
//! Time: O(the entries), each walked once, beside the rule of the call.

use crate::calls::entries::{Callee, Entries, One, argument, read_entries};
use crate::walk::entries::infer;
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_state::waited::{ForGood, Waited};
use luminus_checker_tokens::call::called::entries_left_out;
use luminus_checker_tokens::call::checked::{Answer, checked, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::Kind;
use luminus_rules::{Expected, Fresh, Subject, Typed, Value};

/// What a constructor or a tuple of a type is, for the reading of its
/// entries: erased where the type is of class `ghost` at its declaration.
pub(crate) fn builds(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    type_: Value,
) -> Stopping<Callee> {
    Ok(
        match check
            .rules
            .converting()
            .declared_erased(type_)
            .decided()
            .answered_for_good(ForGood::AnswersAlike)?
        {
            Some(Ok(true)) => Callee::Erased,
            // A class that waits on an unknown counts as one used once: its
            // entries are counted, which an erased one is too, and the rules
            // judge the class once it is known.
            Some(Ok(false)) | None => Callee::Counted,
            Some(Err(refused)) => return Err(refused.wrong().into()),
        },
    )
}

/// The rule of a call, over the entries of the source. Where the type of
/// the function waits on an unknown, so does the call.
///
/// The place of the call meets `result`, the type expected of it, before
/// its entries are checked where the result names no binder that has an
/// entry (`language/proofs.md`, Equal types; `luminus_checker_tokens`,
/// `checked.rs`, `meeting`), and once the call is typed, which the
/// caller asks.
pub(crate) fn call<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: Typed,
    subject: Subject,
    (entries, result): (Children<'s>, Option<Expected>),
) -> Stopping<Typed> {
    let begins = luminus_checker_state::events::Event::Begins;
    luminus_checker_state::checker::happened(&mut check.checker, node, begins);
    let function_type = function.type_();
    // Whether the arguments are counted is the kind of the callee, and
    // whether the call is an action the classes of its binders and its
    // result: a call through a function type whose kind or class is not
    // found yet waits for it.
    let waits = match check.checker.rules.converting().waits_on(function_type)? {
        Some(on) => Some(on),
        None => check
            .checker
            .rules
            .counting()
            .verdict_waits(function_type)?,
    };
    if let Some(on) = waits {
        let step = Step::Call {
            node,
            function,
            subject,
            entries,
        };
        return postpone(check, step, None, on, at_node(node));
    }
    let telescope = check.checker.rules.converting().telescope(function_type)?;
    // A proof whose type is a row over the fields of a constructor has
    // the parameters of the type given already.
    let mut signs = check.checker.rules.converting().signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    let callee = kind_of_callee(&mut check.checker.rules, &telescope)?;
    let filled = read_entries(
        &mut check.checker,
        node,
        entries,
        &signs,
        callee,
        Entries::Values,
        One::ByPlace,
    )?;
    stand_at(check.tokens().checker, at_node(node));
    let count = signs.len();
    let called = check.typing().value(&function)?;
    let left_out = entries_left_out(&check.tokens(), &filled);
    let waiting = luminus_checker_tokens::call::called::entries_waiting(&check.tokens(), &filled);
    let mut met = met_in_one_binder(check, node, function_type, &filled, &left_out)?;
    let last = luminus_checker_tokens::call::given_last(
        &mut check.asking(),
        &telescope,
        &left_out,
        &waiting,
    )?;
    let function = luminus_checker_tokens::call::checked::inferred_here(
        &mut check.tokens().checker.rules,
        function,
    )?;
    let step = check.typing().call(Fresh::NEW, function, &subject, count)?;
    let written = (0..count)
        .map(|position| filled[position].is_some() && !left_out[position])
        .collect();
    let meets = result.map(|result| (node, written, result.type_()));
    luminus_checker_tokens::call::checked::meeting(check, last, step, meets, |check, parameter| {
        let position = parameter.position;
        match met.remove(&position) {
            Some(Met::Binder(type_)) => {
                let type_ = luminus_checker_asking::unify::written_back(
                    &mut check.asking(),
                    type_,
                    parameter.expected,
                )?;
                return Ok(Answer::Given(type_));
            }
            Some(Met::Entry(entry, part)) => {
                let part = checked(&mut check.tokens(), entry, part, parameter.expected)?;
                return Ok(Answer::Given(part));
            }
            None => {}
        }
        // The fuel of a loop that reads a binder given last is given last
        // too.
        if filled[position].is_none()
            && (parameter.last
                || !luminus_checker_tokens::call::goes_last(&check.tokens(), position))
            && let Some(fuel) = luminus_checker_tokens::call::fuel::at_call(
                &mut check.tokens(),
                called,
                &parameter,
                at_node(node),
            )
        {
            return fuel.map(Answer::from);
        }
        argument(check, node, filled[position], parameter, &signs[position])
    })
}

/// What a call gives where its entries meet in one binder.
enum Met {
    /// The binder the call leaves out, given the type they meet in.
    Binder(Value),
    /// An entry walked apart, checked at the type of its binder: read in
    /// the system met, or as it was walked.
    Entry(Node, Typed),
}

/// Where nothing runs, the entries of the binders whose type is one
/// binder the call leaves out meet by the rule of numbers, whichever comes
/// first (`language/values.md`, Propositions over numbers): the binder is
/// the system they meet in, where they are numbers that are no one type,
/// and each entry is read there, a word by its view. An entry with no
/// type of its own takes the type met; one whose type waits leaves the
/// binder to unification. Each entry walked to find its type is given to
/// the call as walked, so no entry is walked twice. O(the binders and the
/// entries).
fn met_in_one_binder(
    check: &mut Walking<'_>,
    call: Node,
    function_type: Value,
    filled: &[Option<Node>],
    left_out: &[bool],
) -> Stopping<luminus_structures::Map<usize, Met>> {
    let mut met = luminus_structures::Map::default();
    if !check.checker.rules.count_kept().position_here().erased() {
        return Ok(met);
    }
    let mut telescope = check.checker.rules.converting().telescope(function_type)?;
    if telescope.given() != 0 {
        return Ok(met);
    }
    // Each binder left out, with the entries whose type is it.
    let mut binders: Vec<(usize, Value, Vec<usize>)> = Vec::new();
    for position in 0..telescope.count() as usize {
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        let weak = check.checker.rules.converting().weak_head(type_)?;
        if let Some(binder) = binders.iter_mut().find(|binder| binder.1 == weak)
            && filled.get(position).copied().flatten().is_some()
            && !left_out[position]
        {
            binder.2.push(position);
        }
        let variable = check.checker.rules.converting().bind(&mut telescope)?;
        if left_out.get(position) == Some(&true) {
            binders.push((position, Value::from(variable), Vec::new()));
        }
    }
    for (binder, _, entries) in binders {
        if entries.len() < 2 {
            continue;
        }
        let mut kinds = Vec::new();
        let mut below_zero = false;
        let mut walked = Vec::new();
        let mut numbers = true;
        for &position in &entries {
            let Some(entry) = filled[position] else {
                continue;
            };
            if crate::operators::operation::takes_its_type(check, entry) {
                below_zero |= crate::operators::operation::below_zero(check, entry);
                continue;
            }
            let part = luminus_rules::Typing::part_apart(check, |check| infer(check, entry))?;
            let type_ = part.type_();
            walked.push((position, entry, part));
            if check.checker.rules.converting().waits_on(type_)?.is_some() {
                numbers = false;
                break;
            }
            match check.checker.rules.converting().numeric(type_)? {
                kind @ (luminus_rules::Numeric::Natural
                | luminus_rules::Numeric::Integer
                | luminus_rules::Numeric::Fixed { .. }) => {
                    kinds.push(kind);
                }
                luminus_rules::Numeric::Part
                | luminus_rules::Numeric::Rational
                | luminus_rules::Numeric::Float { .. }
                | luminus_rules::Numeric::Other => {
                    numbers = false;
                    break;
                }
            }
        }
        // Words of one sign and width meet in their type, as unification
        // has it; a `Natural`, an `Integer` or two types meet by the rule.
        let of_one_type = kinds.windows(2).all(|pair| pair[0] == pair[1])
            && !kinds.iter().any(|kind| {
                matches!(
                    kind,
                    luminus_rules::Numeric::Natural | luminus_rules::Numeric::Integer
                )
            });
        // An entry walked is the call's, at the type of its binder, where
        // the entries do not meet by the rule: walked again, what its walk
        // left waiting would be taken up twice.
        if !numbers || walked.is_empty() || of_one_type {
            for (position, entry, part) in walked {
                met.insert(position, Met::Entry(entry, part));
            }
            continue;
        }
        let form = "arguments that meet in one binder";
        let meet = crate::operators::operation::number_meet(kinds, below_zero);
        let system = match meet {
            luminus_checker_state::operations::Domain::Integer => Role::Integer,
            luminus_checker_state::operations::Domain::Natural
            | luminus_checker_state::operations::Domain::Machine
            | luminus_checker_state::operations::Domain::Part
            | luminus_checker_state::operations::Domain::Rational
            | luminus_checker_state::operations::Domain::Float => Role::Natural,
        };
        let system =
            luminus_checker_asking::library::library(check.asking().checker, call, system, form)?;
        let of = check.typing().as_expected(&system)?;
        let system = check.typing().value(&system)?;
        met.insert(binder, Met::Binder(system));
        // Each entry read in the system they meet in, a word by its view.
        for (position, entry, part) in walked {
            let operand = Operand::Walked { node: entry, part };
            let Operand::Walked { part, .. } =
                crate::operators::comparisons::met(check, entry, form, operand, meet, of)?
            else {
                return Err(Stop::from(luminus_rules::Wrong::malformed()));
            };
            met.insert(position, Met::Entry(entry, part));
        }
    }
    Ok(met)
}

/// Walks a part apart, to find its type before the call it is an
/// operand of is known. A part that gives a new value is bound in front
/// of its statement, as an entry of a call is, and the operand is its
/// name (`language/syntax.md`, Blocks: a call that is no term inside an
/// expression is bound in front "as an operator is"): the call never
/// stands in the type of what the operator gives.
pub(crate) fn walked(check: &mut Walking<'_>, node: Node) -> Stopping<Operand> {
    let began = check.checker.rules.counting().began();
    let part = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
    let part = crate::front::bound_in_front::named(check, node, began, part)?;
    Ok(Operand::Walked { node, part })
}

/// What a function is as a callee, by the kind of its type: erased, or
/// counted where it runs, is tracked or is run by the checker.
fn kind_of_callee(
    check: &mut luminus_rules::Check<'_>,
    telescope: &luminus_rules::Telescope,
) -> Stopping<Callee> {
    Ok(match check.converting().telescope_kind(telescope)? {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    })
}

/// What a function of a type is as a callee.
pub(crate) fn callee_of(check: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<Callee> {
    let telescope = check.converting().telescope(type_)?;
    kind_of_callee(&mut *check, &telescope)
}
