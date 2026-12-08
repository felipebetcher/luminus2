//! **The table of instances** (`language/tokens.md`, The table of
//! instances). A declaration written `#[instance]` is at a slot: the
//! trait its type is, and the former at the head of the type the trait is
//! at (`slot_of`). Each module holds the instances its blocks declare by
//! slot (`Names::instances`). Only the module of the trait or of the
//! former may declare one, and modules form no cycle, so only the one of
//! the two that reaches the other can name both: a slot is read in the
//! file and in the modules of the two (`Members::instance`), and two
//! declarations at a slot can only meet in one module, where the second
//! is LUS1007. This is Rust's orphan rule, with a slot keyed by the whole
//! former, so no two instances overlap; Lean's discrimination tree is
//! here its first level, a hash of the head, since a slot has one
//! candidate and there is nothing to backtrack.
//!
//! At the end of a statement, an unknown whose type is at a slot the
//! table fills is solved with the instance, its binders left out
//! (`from_table`, from `unify.rs`), and again at the end of the
//! definition where the head was open then. A goal that is a judgment
//! is not: its walk reads the instance (`luminus_rules_conversion`,
//! `judgment.rs`), so one instance has one reader and one code. Each binder the result type
//! does not fix is a premise, filled the same way. Resolution is one path
//! of goals, so a goal met again on it loops for certain and is LUS2001;
//! a path that grows stops at the budget of steps.
//!
//! Time: O(1) for a slot and a lookup; resolution is one path of goals,
//! each step bounded by the budget of steps.

use crate::operands::Operand;
use crate::view::Asking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::operations::Domain;
use luminus_checker_state::operations::Spelling;
use luminus_checker_state::resolve::InTable;
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::{Key, Slot};
use luminus_names::operations::{HELD, Held, Operation};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Value;
use luminus_rules::terms::Unknown;

/// The key of a member a rigid head mentions: its block, zero for the
/// block in work, and its number.
pub fn key_of(mentioned: &luminus_rules::Mentioned<'_>) -> Key {
    (
        mentioned
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        mentioned.member,
    )
}

/// Whether a rigid head is a declared former: a `type`, or an `external`
/// that gives a sort. A constructor is none.
pub fn is_former(check: &Checker<'_>, mentioned: &luminus_rules::Mentioned<'_>) -> bool {
    use luminus_rules::terms::Read as _;
    match match mentioned.block {
        Some(block) => block.declaration(mentioned.member),
        None => check.rules.writer().declaration(mentioned.member),
    } {
        Some(
            luminus_rules::terms::Declaration::Former { .. }
            | luminus_rules::terms::Declaration::External { .. },
        ) => true,
        Some(
            luminus_rules::terms::Declaration::Declared { .. }
            | luminus_rules::terms::Declaration::Definition { .. }
            | luminus_rules::terms::Declaration::StaticCell { .. }
            | luminus_rules::terms::Declaration::Constructor { .. },
        )
        | None => false,
    }
}

/// The slot of the table a type is at (`language/tokens.md`, The table
/// of instances): its head, a declared former, which is the trait, and
/// the former at the head of its first argument, of the body of that
/// argument where it is a family (`Check::family_head`). None where the type is
/// no such application. Where the head of its first argument is still
/// open, it waits on it.
pub fn slot_of(check: &mut Checker<'_>, type_: Value) -> Stopping<Option<Slot>> {
    // A judgment by its former, before a definition of one, as `NoSize`,
    // unfolds to what it states.
    let (trait_, argument) = if let Some((judgment, argument)) =
        check.rules.converting().judgment_goal(type_)?
        && let Some(role) = luminus_names::role_table::Role::of_judgment(judgment)
        && let Some(played) = check.members.offered(role)
    {
        (played.key(), argument)
    } else {
        let Some((trait_, Some(arguments))) =
            luminus_checker_report::printer::called_as_it_stands(&mut check.rules, type_)?
        else {
            return Ok(None);
        };
        if arguments.count() == 0 || !is_former(check, &trait_) {
            return Ok(None);
        }
        (
            key_of(&trait_),
            check.rules.converting().argument_at(arguments, 0)?,
        )
    };
    // A trait at a family of tokens, as `Fractional`, is at the former
    // the family's body is headed by.
    let weak = check.rules.converting().family_head(argument)?;
    if let Some(unknown) = check.rules.converting().waits_on(weak)? {
        return Err(luminus_checker_state::checker::waits(unknown));
    }
    match luminus_checker_report::printer::called_as_it_stands(&mut check.rules, weak)? {
        Some((former, _)) if is_former(check, &former) => Ok(Some((trait_, key_of(&former)))),
        _ => Ok(None),
    }
}

/// Whether the table may fill a binder of a type: a declared former
/// applied to a type, whose head a call may fix at any former. A binder
/// of it that writes `= _` is found there, at a call whose former has an
/// instance.
pub fn of_the_table(check: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<bool> {
    Ok(matches!(
        luminus_checker_report::printer::called_as_it_stands(&mut *check, type_).refused_as_none()?,
        Some(Some((_, Some(arguments)))) if arguments.count() > 0
    ))
}

/// The stage of the table of instances (`language/tokens.md`, The table
/// of instances): an unknown whose type is at a slot the table fills is
/// solved with that instance, each of its binders left out. Its result
/// type fixes those it mentions, and each other is a premise, an unknown
/// the end of the statement fills as it fills any, the table included,
/// one link further down the chain of this one. A goal that repeats one
/// of its ancestors loops for certain, since each slot has one instance,
/// and is refused; a chain that grows stops at the budget of steps,
/// which only refuses. False where the type is at no slot the table
/// fills, or the head of its first argument is still open. Run in the
/// scope the unknown was made in.
///
/// Time: three lookups, the binders of the instance, one comparison of
/// its result type, and one for each ancestor of the goal.
// tidy(decides unify_fit): a fit tried and given up: whether a premise asks the goal of an instance
// above it on the chain of the table
pub fn from_table(
    check: &mut Asking<'_, '_>,
    (_, ended): (&ByStages, bool),
    unknown: Unknown,
    type_: Value,
) -> Stopping<bool> {
    // A goal that is a judgment is read by its walk, which reads the
    // instance of a declared former it meets and fails at the first
    // premise that fails with the judgment's code
    // (`luminus_rules_conversion`, `judgment.rs`): one reader of an
    // instance (`language/proofs.md`, Objective).
    if check
        .checker
        .rules
        .converting()
        .judgment_goal(type_)?
        .is_some()
    {
        return Ok(false);
    }
    // A slot not known yet waits, and no stage after this one answers
    // before it; where its statement has ended (`ended`), each stage
    // reads its question as it stands, and the table answers nothing
    // (`language/syntax.md`, What is left out).
    let slot = match Waited::keeping(slot_of(check.checker, type_)) {
        Ok(AnswerOrWait::Answer(Some(slot))) => slot,
        Ok(AnswerOrWait::Answer(None)) => return Ok(false),
        Ok(AnswerOrWait::Waits(_)) if ended => return Ok(false),
        Ok(AnswerOrWait::Waits(on)) => return Err(luminus_checker_state::checker::waits(on)),
        Err(stopped) => return Err(stopped.into()),
    };
    let (block, member) = match check.checker.members.instance(slot) {
        InTable::Absent => return Ok(false),
        InTable::RestsOn(name, failure) => {
            return Err(luminus_checker_state::resolve::untyped(
                &mut check.checker.here,
                name,
                failure,
            ));
        }
        InTable::Declared(block, member) => (block, member),
    };
    let at = luminus_checker_state::checker::unknowns(check.checker)
        .entry(unknown)
        .place;
    // The chain of goals above this one.
    let mut above = check.asking.premises.get(&unknown).copied();
    while let Some((parent, parent_slot, parent_type)) = above {
        if parent_slot == slot {
            let same = matches!(
                luminus_checker_state::checker::attempt(check, |check| {
                    let same = crate::unify::fit(check, type_, parent_type)
                        .refused_as_none()?
                        .is_some()
                        && crate::unify::fit(check, parent_type, type_)
                            .refused_as_none()?
                            .is_some();
                    Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
                        same,
                    ))
                })?,
                luminus_checker_state::checker::Tried::GivenUp(true)
            );
            if same {
                return Err(check.checker.error_found_by(
                    Code::TypeMismatch,
                    "tokens.md#traits-and-instances",
                    at,
                    Message::new(
                        "the instance the table gives here asks, through its premises, for itself: the chain of instances does not end",
                    ),
                ));
            }
        }
        above = check.asking.premises.get(&parent).copied();
    }
    let target = match block {
        Some(block) => check.checker.rules.import(block, member),
        None => luminus_rules::terms::Target::Own(member),
    };
    // Given up where the instance is of another type (true), or does
    // not solve the unknown (false).
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let (arguments, instance_type, offered) = applied(check, target, at)?;
        for (premise, _, type_of) in &arguments {
            check
                .asking
                .premises
                .insert(*premise, (unknown, slot, *type_of));
        }
        // A judgment is compared by the type it is of, before a definition
        // of one unfolds.
        let (offered_type, asked_type) = match (
            check
                .checker
                .rules
                .converting()
                .judgment_goal(instance_type)?,
            check.checker.rules.converting().judgment_goal(type_)?,
        ) {
            (Some((_, offered)), Some((_, asked))) => (offered, asked),
            _ => (instance_type, type_),
        };
        if crate::unify::fits_or_waits(check, offered_type, asked_type)
            .refused_as_none()?
            .is_none()
        {
            return Ok(Tried::GivenUp(true));
        }
        Ok(
            match check
                .checker
                .rules
                .writing()
                .solve_to(unknown, offered, None)?
                .refused_as_none()?
            {
                Some(()) => Tried::Kept(()),
                None => Tried::GivenUp(false),
            },
        )
    })?;
    if let Tried::GivenUp(true) = tried {
        let written = luminus_checker_report::printer::printed(check.checker, type_);
        return Err(check.checker.error_found_by(
            Code::TypeMismatch,
            "tokens.md#traits-and-instances",
            at,
            Message::new("the instance the table gives at the head of `{type}` is of another type")
                .with("type", Named::Text(written)),
        ));
    }
    Ok(matches!(tried, Tried::Kept(())))
}

/// The binders of a member applied, each an unknown with its value and
/// its type, the result type, and the member applied to them.
type Applied = (Vec<(Unknown, Value, Value)>, Value, Value);

/// A member applied with each binder left out, an unknown the end of the
/// statement fills, made at `at`: each unknown with its value and its
/// type, the result type, and the application. Whoever applies it fixes
/// what it can by unifying that result with the type it asks. The types
/// are read under the one mention the application writes, so what fills
/// a binder is typed at the levels the rules read it at.
fn applied(
    check: &mut Asking<'_, '_>,
    target: luminus_rules::terms::Target,
    at: impl luminus_checker_state::checker::Where,
) -> Stopping<Applied> {
    let (member, type_) = crate::unify::applied(check, luminus_rules::Callee::Member(target), &[])?;
    let mut arguments = Vec::new();
    let mut applied = member;
    // Each function type is one call, up to the judgment or the trait it
    // gives: a judgment defined as a function type, as `Plain`, is the
    // instance's result and no binder of it.
    let read = check.read_goal_head(
        type_,
        &mut |check, function| {
            let mut telescope = check.checker.rules.converting().telescope(function)?;
            let mut values = Vec::new();
            for _ in 0..telescope.count() {
                let name = check.typing().binder_shape(&telescope)?.name;
                let expected = check.typing().parameter_expected(&telescope)?;
                let role = luminus_checker_state::unknowns::Purpose::Binder {
                    name,
                    default: None,
                };
                let (unknown, typed) =
                    crate::unify::unknown_at(check.checker(), expected, at, role)?;
                let value = check.typing().value(&typed)?;
                crate::unify::give_fitted(check, &mut telescope, value)?;
                arguments.push((unknown, value, expected.type_()));
                values.push(value);
            }
            if !values.is_empty() {
                applied =
                    crate::unify::applied(check, luminus_rules::Callee::Value(applied), &values)?.0;
            }
            Ok::<_, luminus_checker_state::checker::Stop>(Some(
                check.checker.rules.converting().result(&telescope)?,
            ))
        },
        &mut |check, head| Ok(check.checker.rules.converting().judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => type_,
    };
    Ok((arguments, type_, applied))
}

/// Where the table gives the type of an operation's operands no
/// instance of its trait holding it: LUS1004 where the run has no trait
/// of that role, or no former of the number `domain` names, naming the
/// form, and LUS2001 where the type has no instance of it, as a part has
/// no `-`, or as a type that is no number has none where the operation
/// is erased (`language/values.md`, Where an operator stands).
pub fn no_instance(
    check: &mut Checker<'_>,
    node: Node,
    spelling: Spelling<'_>,
    operation: Operation,
    domain: Option<Domain>,
) -> Stop {
    let role = HELD
        .iter()
        .find(|(_, _, what)| *what == Held::Operation(operation))
        .map(|(role, _, _)| *role);
    let at = luminus_checker_state::checker::node(node);
    for role in role.into_iter().chain(domain.map(Domain::former)) {
        if let Err(stop) = check.needed(role, at, spelling.form()) {
            return stop;
        }
    }
    check.error_found_by(
        Code::TypeMismatch,
        "values.md#operators",
        at_node(node),
        Message::new("{operator} is no operation of this type: the table gives it no instance of the trait that holds it")
            .with("operator", Named::Text(spelling.form().to_owned())),
    )
}

/// LUS2016 at an operator where code runs, at a type that is no number
/// of the table (`language/values.md`, Where an operator stands): its
/// operation is neither erased nor an instruction, so the operator would
/// hide a call. Where the table gives the type an instance of the trait,
/// the fix writes the call through that instance's field, `field`, with
/// the operands as its entries; with no such field, or no instance, the
/// error has no fix.
pub fn beyond_numbers(
    check: &mut Asking<'_, '_>,
    node: Node,
    spelling: Spelling<'_>,
    (trait_, field): (Role, Option<&'static str>),
    type_: Value,
    operands: [&Operand; 2],
) -> Stop {
    let mut fix = None;
    if let Some(field) = field
        && let Some(written) = instance_written(check.checker(), trait_, type_)
    {
        let statement = check.checker.here.statement();
        let texts: Option<Vec<&str>> = operands
            .iter()
            .map(|operand| match operand {
                Operand::Node(node) | Operand::Walked { node, .. } => {
                    Some(luminus_checker_report::written::text(statement, *node))
                }
                Operand::LeftOut(_) | Operand::Value { .. } | Operand::Values { .. } => None,
            })
            .collect();
        if let Some([a, b]) = texts.as_deref() {
            fix = Some(format!("{written}.{field}(a = {a}, b = {b})"));
        }
    }
    let place = check.checker.here.place(at_node(node));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::OperatorCannotBeUsed,
        place,
        Message::new(
            "{operator} at a type that is no number runs a call here, which an operator does not hide: write the call",
        )
        .with("operator", Named::Text(spelling.form().to_owned())),
    )
    .found_by("values.md#operators");
    if let Some(fix) = fix {
        diagnostic = diagnostic.with_edit(place, fix);
    }
    check.checker.said.say(diagnostic);
    Stop::Reported
}

/// The name the file writes the instance of a trait at the head of a
/// type by, where the table holds one: for the fix of a message, which
/// names none where the head waits.
#[expect(
    clippy::disallowed_methods,
    reason = "the words of a message: what waits is not named"
)]
// tidy(drops_error): the words of the fix of a message: an instance whose head waits is not named
fn instance_written(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    trait_: Role,
    type_: Value,
) -> Option<String> {
    let trait_ = check.members.offered(trait_)?.key();
    let (former, _) =
        luminus_checker_report::printer::called_as_it_stands(&mut check.rules, type_).ok()??;
    match check.members.instance((trait_, key_of(&former))) {
        InTable::Declared(Some(block), member) => check
            .members
            .names()
            .written(block, member)
            .map(|(_, text)| text.to_owned()),
        InTable::Declared(None, member) => check
            .members
            .own()
            .iter()
            .find(|(_, own)| own.member == Some(member))
            .map(|(name, _)| (*name).to_owned()),
        InTable::RestsOn(..) | InTable::Absent => None,
    }
}

/// That a stage is asked by the driver of stages: the table of
/// instances, a hypothesis and the deciders each take one, and `staged`
/// is its one maker, so no other place runs a stage of its own.
pub struct ByStages(pub ());
