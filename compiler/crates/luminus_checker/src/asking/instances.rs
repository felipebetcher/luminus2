//! **The table of instances** (`language/tokens.md`, The table of
//! instances). A declaration written `#[instance]` is at a slot: the
//! trait its type is, and the former at the head of the type the trait is
//! at (`slot_of`). Each module holds the instances its blocks declare by
//! slot (`Names::instances`). Only the module of the trait or of the
//! former may declare one, and modules form no cycle, so only the one of
//! the two that reaches the other can name both: a slot is read in the
//! file and in the modules of the two (`Elaboration::instance`), and two
//! declarations at a slot can only meet in one module, where the second
//! is LUS1007. This is Rust's orphan rule, with a slot keyed by the whole
//! former, so no two instances overlap; Lean's discrimination tree is
//! here its first level, a hash of the head, since a slot has one
//! candidate and there is nothing to backtrack.
//!
//! At the end of a statement, an unknown whose type is at a slot the
//! table fills is solved with the instance, its binders left out
//! (`from_table`, from `asking/unify.rs`), and again at the end of the
//! definition where the head was open then. Each binder the result type
//! does not fix is a premise, filled the same way. Resolution is one path
//! of goals, so a goal met again on it loops for certain and is LUS2001;
//! a path that grows stops at the budget of steps.
//!
//! Time: O(1) for a slot and a lookup; resolution is one path of goals,
//! each step bounded by the budget of steps.

use crate::search::decisions::{HELD, Held};
use crate::source::names::{Key, Slot};
use crate::source::role_table::Role;
use crate::state::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::state::resolve::{InTable, Instanced};
use crate::walk::expression::Operand;
use crate::walk::operators::{Domain, Operation, Spelling};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_syntax::Node;

impl<'s> crate::state::elaboration::Elaboration<'s> {
    /// The instance at a slot, as whoever reads the table outside this
    /// module takes it: the member, of a block admitted or of the block in
    /// work, or none where the table holds none. An instance whose
    /// declaration failed may be the one, so what asked rests on it, and
    /// that is its error (`resolve::untyped`): no reader takes a failed
    /// instance for none, since `instance` is this module's.
    pub(crate) fn instance_told(
        &mut self,
        slot: Slot,
    ) -> Result<Option<Instanced<'s>>, crate::state::elaboration::Stop> {
        match self.instance(slot) {
            InTable::Declared(block, member) => Ok(Some((block, member))),
            InTable::Absent => Ok(None),
            InTable::RestsOn(name, failure) => {
                Err(crate::state::resolve::untyped(self, name, failure))
            }
        }
    }
}

/// The key of a member a rigid head mentions: its block, zero for the
/// block in work, and its number.
pub(crate) fn key_of(mentioned: &luminus_rules::Mentioned<'_>) -> Key {
    (
        mentioned
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        mentioned.member,
    )
}

/// Whether a rigid head is a declared former: a `type`, or an `external`
/// that gives a sort. A constructor is none.
pub(crate) fn is_former(check: &Elaborator<'_>, mentioned: &luminus_rules::Mentioned<'_>) -> bool {
    use luminus_rules::terms::Read as _;
    matches!(
        match mentioned.block {
            Some(block) => block.declaration(mentioned.member),
            None => check.writer().declaration(mentioned.member),
        },
        Some(
            luminus_rules::terms::Declaration::Former { .. }
                | luminus_rules::terms::Declaration::External { .. }
        )
    )
}

/// The slot of the table a type is at (`language/tokens.md`, The table
/// of instances): its head, a declared former, which is the trait, and
/// the former at the head of its first argument, of the body of that
/// argument where it is a family (`Check::family_head`). None where the type is
/// no such application; the unknown it waits on where the head of its
/// first argument is still open.
///
/// # Errors
///
/// What reading the type refuses.
pub(crate) fn slot_of(
    check: &mut Elaborator<'_>,
    type_: Value,
) -> Result<Option<Slot>, luminus_rules::Refusal> {
    // A judgment by its former, before a definition of one, as `NoSize`,
    // unfolds to what it states.
    let (trait_, argument) = if let Some((judgment, argument)) = check.judgment_goal(type_)?
        && let Some(role) = crate::source::role_table::Role::of_judgment(judgment)
        && let Some((block, member)) = check.elaboration.role(role)
    {
        ((std::sync::Arc::as_ptr(block) as usize, member), argument)
    } else {
        let Some((trait_, Some(arguments))) =
            crate::report::printer::called_as_it_stands(check, type_)?
        else {
            return Ok(None);
        };
        if arguments.count() == 0 || !is_former(check, &trait_) {
            return Ok(None);
        }
        (key_of(&trait_), check.argument_at(arguments, 0)?)
    };
    // A trait at a family of tokens, as `Fractional`, is at the former
    // the family's body is headed by.
    let weak = check.family_head(argument)?;
    if let Some(unknown) = check.waits_on(weak)? {
        return Err(luminus_rules::Refusal::Stuck(unknown));
    }
    match crate::report::printer::called_as_it_stands(check, weak)? {
        Some((former, _)) if is_former(check, &former) => Ok(Some((trait_, key_of(&former)))),
        _ => Ok(None),
    }
}

/// Whether the table may fill a binder of a type: a declared former
/// applied to a type, whose head a call may fix at any former. A binder
/// of it that writes `= _` is found there, at a call whose former has an
/// instance.
pub(crate) fn of_the_table(check: &mut Elaborator<'_>, type_: Value) -> bool {
    matches!(
        crate::report::printer::called_as_it_stands(check, type_),
        Ok(Some((_, Some(arguments)))) if arguments.count() > 0
    )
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
pub(crate) fn from_table(
    check: &mut Elaborator<'_>,
    _: &crate::tokens::stages::ByStages,
    unknown: Unknown,
    type_: Value,
) -> Elab<bool> {
    let slot = match slot_of(check, type_) {
        Ok(Some(slot)) => slot,
        Ok(None) | Err(luminus_rules::Refusal::Stuck(_)) => return Ok(false),
        Err(luminus_rules::Refusal::Wrong(wrong) | luminus_rules::Refusal::Differs(wrong, _)) => {
            return Err(wrong.into());
        }
    };
    let (block, member) = match check.elaboration.instance(slot) {
        InTable::Absent => return Ok(false),
        InTable::RestsOn(name, failure) => {
            return Err(crate::state::resolve::untyped(
                &mut check.elaboration,
                name,
                failure,
            ));
        }
        InTable::Declared(block, member) => (block, member),
    };
    let at = crate::state::elaboration::unknowns(check)
        .entry(unknown)
        .place
        .at;
    // The chain of goals above this one.
    let mut above = check.elaboration.premises.get(&unknown).copied();
    while let Some((parent, parent_slot, parent_type)) = above {
        if parent_slot == slot {
            let same = matches!(
                crate::state::elaboration::attempt(check, |check| {
                    Ok(crate::state::elaboration::Tried::<(), _>::GivenUp(
                        crate::asking::unify::fit(check, type_, parent_type).is_ok()
                            && crate::asking::unify::fit(check, parent_type, type_).is_ok(),
                    ))
                })?,
                crate::state::elaboration::Tried::GivenUp(true)
            );
            if same {
                return Err(check.elaboration.error_found_by(
                    Code::TypeMismatch,
                    "tokens.md#traits-and-instances",
                    at,
                    Message::new(
                        "the instance the table gives here asks, through its premises, for itself: the chain of instances does not end",
                    ),
                ));
            }
        }
        above = check.elaboration.premises.get(&parent).copied();
    }
    let target = match block {
        Some(block) => check.check.import(block, member),
        None => luminus_rules::terms::Target::Own(member),
    };
    // Given up where the instance is of another type (true), or does
    // not solve the unknown (false).
    use crate::state::elaboration::Tried;
    let tried = crate::state::elaboration::attempt(check, |check| {
        let (arguments, instance_type, offered) = applied(check, target, at)?;
        for (premise, _, type_of) in &arguments {
            check
                .elaboration
                .premises
                .insert(*premise, (unknown, slot, *type_of));
        }
        // A judgment is compared by the type it is of, before a definition
        // of one unfolds.
        let (offered_type, asked_type) = match (
            check.judgment_goal(instance_type)?,
            check.judgment_goal(type_)?,
        ) {
            (Some((_, offered)), Some((_, asked))) => (offered, asked),
            _ => (instance_type, type_),
        };
        if crate::asking::unify::fits_or_waits(check, offered_type, asked_type).is_err() {
            return Ok(Tried::GivenUp(true));
        }
        Ok(match check.solve_to(unknown, offered, None)?.is_ok() {
            true => Tried::Kept(()),
            false => Tried::GivenUp(false),
        })
    })?;
    if let Tried::GivenUp(true) = tried {
        let written = crate::report::printer::printed(check, type_);
        return Err(check.elaboration.error_found_by(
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
pub(crate) type Applied = (Vec<(Unknown, Value, Value)>, Value, Value);

/// A member applied with each binder left out, an unknown the end of the
/// statement fills, made at `at`: each unknown with its value and its
/// type, the result type, and the application. Whoever applies it fixes
/// what it can by unifying that result with the type it asks. The types
/// are read under the one mention the application writes, so what fills
/// a binder is typed at the levels the rules read it at.
pub(crate) fn applied(
    check: &mut Elaborator<'_>,
    target: luminus_rules::terms::Target,
    at: crate::source::names::At,
) -> Elab<Applied> {
    let (member, type_) =
        crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), &[])?;
    let mut arguments = Vec::new();
    let mut applied = member;
    // Each function type is one call, up to the judgment or the trait it
    // gives: a judgment defined as a function type, as `Plain`, is the
    // instance's result and no binder of it.
    let read = check.goal_head(
        type_,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            let mut values = Vec::new();
            for _ in 0..telescope.count() {
                let name = check.binder_shape(&telescope)?.name;
                let expected = check.parameter_expected(&telescope)?;
                let role = crate::state::unknowns::Purpose::Binder {
                    name,
                    default: None,
                    owed: None,
                };
                let (unknown, typed) = crate::asking::unify::unknown_at(check, expected, at, role)?;
                let value = check.value(&typed)?;
                crate::asking::unify::give_fitted(check, &mut telescope, value)?;
                arguments.push((unknown, value, expected.type_()));
                values.push(value);
            }
            if !values.is_empty() {
                applied = crate::asking::unify::applied(
                    check,
                    luminus_rules::Callee::Value(applied),
                    &values,
                )?
                .0;
            }
            Ok::<_, crate::state::elaboration::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => type_,
    };
    Ok((arguments, type_, applied))
}

/// Where the table gives the number of an operation no instance of its
/// trait holding it: LUS1004 where the run has no trait of that role,
/// naming the form, and LUS2001 where the number has no instance of it,
/// as a part has no `-`.
pub(crate) fn no_instance(
    check: &mut Elaborator<'_>,
    node: Node,
    spelling: Spelling<'_>,
    operation: Operation,
    domain: Domain,
) -> Stop {
    let role = HELD
        .iter()
        .find(|(_, _, what)| *what == Held::Operation(operation))
        .map(|(role, _, _)| *role);
    if let Some(role) = role
        && role_key(check, role).is_none()
    {
        return crate::asking::library::missing(check, node, role, spelling.form());
    }
    if role_key(check, domain.former()).is_none() {
        return crate::asking::library::missing(check, node, domain.former(), spelling.form());
    }
    check.elaboration.error_found_by(
        Code::TypeMismatch,
        "values.md#operators",
        at_node(node),
        Message::new("{operator} is no operation of this number: the table gives it no instance of the trait that holds it")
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
pub(crate) fn beyond_numbers(
    check: &mut Elaborator<'_>,
    node: Node,
    spelling: Spelling<'_>,
    (trait_, field): (Role, Option<&'static str>),
    type_: Value,
    operands: [&Operand; 2],
) -> Stop {
    let mut fix = None;
    if let Some(field) = field
        && let Some(written) = instance_written(check, trait_, type_)
    {
        let statement = check.elaboration.statement;
        let texts: Option<Vec<&str>> = operands
            .iter()
            .map(|operand| match operand {
                Operand::Node(node) | Operand::Walked { node, .. } => {
                    Some(statement.node_text(*node))
                }
                Operand::LeftOut(_) | Operand::Value { .. } | Operand::Values { .. } => None,
            })
            .collect();
        if let Some([a, b]) = texts.as_deref() {
            fix = Some(format!("{written}.{field}(a = {a}, b = {b})"));
        }
    }
    let run = &mut check.elaboration;
    let place = run.place(at_node(node));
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
    run.logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The name the file writes the instance of a trait at the head of a
/// type by, where the table holds one.
pub(crate) fn instance_written(
    check: &mut Elaborator<'_>,
    trait_: Role,
    type_: Value,
) -> Option<String> {
    let (block, member) = check.elaboration.role(trait_)?;
    let trait_ = (std::sync::Arc::as_ptr(block) as usize, member);
    let (former, _) = crate::report::printer::called_as_it_stands(check, type_).ok()??;
    let run = &check.elaboration;
    match run.instance((trait_, key_of(&former))) {
        InTable::Declared(Some(block), member) => run
            .names
            .written(block, member)
            .map(|(_, text)| text.to_owned()),
        InTable::Declared(None, member) => run
            .own
            .iter()
            .find(|(_, own)| own.member == Some(member))
            .map(|(name, _)| (*name).to_owned()),
        InTable::RestsOn(..) | InTable::Absent => None,
    }
}

/// The key of a role's member: of a block admitted, or of the block in
/// work.
pub(crate) fn role_key(check: &mut Elaborator<'_>, role: Role) -> Option<Key> {
    if let Some((block, member)) = check.elaboration.role(role) {
        return Some((std::sync::Arc::as_ptr(block) as usize, member));
    }
    check
        .elaboration
        .role_in_work(role)
        .map(|member| (0, member))
}
