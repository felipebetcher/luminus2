//! A statement of a block (`language/syntax.md`, Blocks): what it binds,
//! a name, a pattern, a module or a field of one, and what a value a
//! block binds by name is, a `type`, a function whose signature was read
//! where it is written, or a plain value. A pattern that takes a tuple or
//! a record apart is one statement that opens the value, and a pattern
//! inside it one more statement on that field, so patterns are flat in
//! the sequence whatever their nesting. A `match` on a record is written
//! the same way, since a record is taken apart by its fields alone.
//!
//! Time: O(1) for each statement beside the walk of its parts.

use crate::blocks::binding::{Declared, bind, bind_with, frame_array_bound};
use crate::blocks::block::unit_typed;
use crate::places::operand::operand;
use crate::walk::entries::{form_walked, infer, not_built};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{
    Binding, Declaring, Expression, FunctionWritten, Name, Node, PartWithEnds, Statement,
    StatementForm,
};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{Answered as _, Stopping, node as at_node};
use luminus_checker_state::waited::Ending;
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::marks::{Marking, marking};
use luminus_names::names::Stands;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::Typed;

/// What a value a block binds by name is: a `type`, a function whose
/// signature was read (`local.rs`), or any other value.
enum ByName {
    Type,
    Function(crate::definitions::local::Function),
    Value,
}

/// What a value a block binds by name is: a `type` is a member of its
/// own, and so is a function with a key where code runs, whose signature
/// is read here, once (`local.rs`).
fn bound_by_name(check: &mut Walking<'_>, value: Node) -> Stopping<ByName> {
    let statement = check.checker.here.statement();
    let form = match marking(statement, value) {
        Marking::Type(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Kind(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => value,
    };
    let in_front = check
        .tokens
        .token_frames()
        .any::<luminus_checker_tokens::in_front::Front>();
    if statement.expression(form).inductive_type().is_some() {
        return Ok(match in_front {
            true => ByName::Type,
            false => ByName::Value,
        });
    }
    let function = match statement.expression(value).function() {
        Some(FunctionWritten::Function { .. }) => true,
        Some(FunctionWritten::Lambda { .. } | FunctionWritten::Type { .. }) | None => false,
    };
    if !check.checker.rules.count_kept().position_here().in_code() || !in_front || !function {
        return Ok(ByName::Value);
    }
    crate::definitions::local::read(check, value).map(ByName::Function)
}

/// A value a block binds by name that is not a plain value (`bound_by_name`):
/// the member of its own, or the function with the signature read.
fn member_or_function(
    check: &mut Walking<'_>,
    item: Node,
    (name, value): (Name, Node),
    by_name: ByName,
) -> Stopping<()> {
    let statement = check.checker.here.statement();
    match by_name {
        ByName::Type => {
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Kind(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => (None, value),
            };
            crate::definitions::local::type_(check, name, class, form)
        }
        ByName::Function(crate::definitions::local::Function::Member(signature)) => {
            crate::definitions::local::function(check, name, value, signature)
        }
        ByName::Function(crate::definitions::local::Function::InBody(signature)) => {
            let mut signature = Some(signature);
            let mut walk = |check: &mut Walking<'_>| {
                let signature = signature.take().ok_or(luminus_rules::Wrong::malformed())?;
                crate::functions::function::infer_function(check, value, signature.in_body())
            };
            let (_, binding) = bind_with(check, Some(name), None, value, Some(&mut walk))?;
            addressed(check, item, name, binding)
        }
        ByName::Value => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// A binding of the source just made: one that hides a variable a loop
/// in work writes is marked so (`writes.rs`, `hiding`), and one that has a
/// cell (`place.rs`, `has_cell`) has its name stand for the cell from
/// here on.
fn addressed<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    local: luminus_rules::Local,
) -> Stopping<()> {
    crate::writes::hiding(check, check.checker.here.statement().text(name), local);
    if !crate::places::place::has_cell(check, name, local)? {
        return Ok(());
    }
    crate::places::cells::bind(check, item, name, local)
}

// tidy(forces_wait decided_for_the_block): how a binding by a pattern takes its value apart, read
// where the statement of its value ends (`language/syntax.md`, Unification; `match`, The scrutinee)
pub(super) fn statement<'s>(check: &mut Walking<'s>, item: Node) -> Ending<()> {
    let source = check.checker.here.statement();
    if form_walked(check, item, |check| module_bound(check, item))? {
        return Ok(());
    }
    if let Some(bound) = binds_a_name(source, item) {
        return form_walked(check, item, |check| name_bound(check, item, bound));
    }
    let is_loop = |value| match source.expression(value).part_with_ends() {
        Some(PartWithEnds::Loop { .. }) => true,
        Some(PartWithEnds::Block { .. } | PartWithEnds::Match { .. }) | None => false,
    };
    match source.statement(item) {
        // A loop as a statement gives no value: its exits give none, and
        // a `break` with one is LUS2027 (`path_end.rs`).
        StatementForm::Expression(value) if is_loop(value) => form_walked(check, value, |check| {
            let unit = unit_typed(&mut check.checker, value)?;
            let unit = check.typing().value(&unit)?;
            bind(check, None, Some(Declared::Of(unit, false)), value).map(|_| ())
        }),
        StatementForm::Expression(value) => form_walked(check, value, |check| {
            bind(check, None, None, value).map(|_| ())
        }),
        StatementForm::Binding {
            pattern,
            value,
            exits,
        } => {
            let others = match exits {
                Some(exits) => crate::patterns::rows::branches(source, exits),
                None => Vec::new(),
            };
            match source.pattern(pattern).discards() && others.is_empty() {
                true => form_walked(check, value, |check| {
                    bind(check, None, None, value).map(|_| ())
                }),
                // The binding is the `match` whose first row goes on with
                // the rest of the block (`matches.rs`, `case_on`).
                false => form_walked(check, value, |check| {
                    let walked =
                        crate::patterns::matches::scrutinee_walked(check, value, Some(pattern))?;
                    // How the binding takes its value apart is decided for
                    // the rest of the block: what its split reads is read
                    // where its statement ends.
                    let (type_, read) = (walked.get().0.type_(), walked.get().1);
                    luminus_checker_tokens::waits::stages::decided_for_the_block(check, |check| {
                        match crate::patterns::tree::split_waits(
                            &mut check.asking(),
                            type_,
                            read,
                            &others,
                            Some(pattern),
                        )? {
                            Some(on) => Err(luminus_checker_state::checker::waits(on)),
                            None => Ok(()),
                        }
                    })?;
                    crate::patterns::rows::in_block(check, |_, writing| {
                        writing.new_statement();
                        Ok(())
                    })?;
                    crate::patterns::matches::case_on(
                        check,
                        (item, value),
                        &others,
                        Some(pattern),
                        walked,
                        None,
                    )
                    .map(|_| ())
                }),
            }
        }
        StatementForm::Write { name, steps, value } => form_walked(check, item, |check| {
            crate::writes::write(check, item, name, steps, value)
        }),
        StatementForm::Definition { .. }
        | StatementForm::Declaration { .. }
        | StatementForm::External { .. }
        | StatementForm::Error => Err(not_built(
            &mut check.checker,
            item,
            "this statement in a block",
            "syntax.md#blocks",
        )
        .into()),
    }
}

/// A statement that binds one name to a value, its declared type where it
/// writes one: a definition, or a binding by a bare name with no branch
/// after `else`. Both are one statement (`language/syntax.md`, Blocks).
fn binds_a_name(source: Statement<'_>, item: Node) -> Option<(Name, Option<Node>, Node)> {
    let form = source.statement(item);
    match form.declaring() {
        Some(Declaring::Definition {
            name,
            declared_type,
            value,
        }) => return Some((name, declared_type, value)),
        Some(Declaring::Declaration { .. } | Declaring::External { .. }) | None => {}
    }
    let binding = form.binding()?;
    if !binding
        .exits
        .is_none_or(|exits| crate::patterns::rows::branches(source, exits).is_empty())
    {
        return None;
    }
    source
        .pattern(binding.pattern)
        .bare()
        .map(|name| (name, None, binding.value))
}

/// The statement that binds one name: a `type` a block binds by name, and
/// a function with a key where code runs, is a member of its own
/// (`local.rs`); a declared type a start reads is that start's
/// (`starts.rs`); a call of `alloca` is the local with an address it is
/// (`frame_array_bound`); any other value is bound by `bind`.
fn name_bound<'s>(
    check: &mut Walking<'s>,
    item: Node,
    (name, declared, value): (Name, Option<Node>, Node),
) -> Stopping<()> {
    let Some(declared_type) = declared else {
        let by_name = bound_by_name(check, value)?;
        if !matches!(by_name, ByName::Value) {
            return member_or_function(check, item, (name, value), by_name);
        }
        if frame_array_bound(check, item, name, value)? {
            return Ok(());
        }
        let (_, binding) = bind(check, Some(name), None, value)?;
        return addressed(check, item, name, binding);
    };
    if crate::places::starts::is_start(check.checker.here.statement(), value)
        && crate::places::starts::binding(check, item, name, declared_type, value)?
    {
        return Ok(());
    }
    // The type written for the name is read where the name comes into
    // scope, after its value (`language/syntax.md`, Blocks).
    let (_, binding) = crate::writes::typed_after(check, Some(value), |check| {
        bind(
            check,
            Some(name),
            Some(Declared::Written(declared_type)),
            value,
        )
    })?;
    addressed(check, item, name, binding)
}

/// The value a pattern takes apart, inferred: where the pattern is a
/// tuple pattern and the value an operator or a call of the function of
/// an operation, its result and its equation, which the pattern names
/// (`language/values.md`, Hoisting). The pattern of a binding, and the
/// first row of a `match`, which is the pattern of the binding the
/// `match` stands for (`language/syntax.md`, Patterns in a binding).
pub(crate) fn taken_apart(check: &mut Walking<'_>, value: Node, pattern: Node) -> Stopping<Typed> {
    let source = check.checker.here.statement();
    let tuple = source
        .pattern(pattern)
        .apart()
        .is_some_and(|(head, _)| head.is_tuple());
    match (tuple, source.expression(value)) {
        (true, Expression::Operation { operands, .. }) => {
            stand_at(check.tokens().checker, at_node(value));
            crate::operators::operation::operation(
                check,
                value,
                operands,
                None,
                crate::operators::operation::Read::Whole,
            )
            .map_err(|stop| blame(&mut check.checker, stop, at_node(value)))
        }
        // And so on the function of an operation.
        (true, Expression::Operand { primary, postfixes }) => {
            let whole = crate::operators::operation::Read::Whole;
            operand(check, value, primary, postfixes, (whole, None))
        }
        _ => Ok(infer(check, value)?),
    }
}

/// A statement of a block that binds a module, a field of one, or names
/// by a pattern on a module: each name is bound, to the end of the
/// block, to what the path ends in, and the sequence gets no statement,
/// since a module has no term. Answers whether the statement was one.
fn module_bound<'s>(check: &mut Walking<'s>, item: Node) -> Stopping<bool> {
    let source = check.checker.here.statement();
    let (pattern, value) = match binds_a_name(source, item) {
        Some((name, None, value)) => (Err(name), value),
        Some((_, Some(_), _)) => return Ok(false),
        None => {
            let Some(Binding {
                pattern,
                value,
                exits: None,
            }) = source.statement(item).binding()
            else {
                return Ok(false);
            };
            let Some(fields) = source.pattern(pattern).on_module() else {
                return Ok(false);
            };
            (Ok(fields), value)
        }
    };
    let Some(stands) = luminus_checker_state::resolve::stands_for(&mut check.checker, value)?
    else {
        return Ok(false);
    };
    // A name bound to a member is the member's: its mention is walked
    // where the statement stands, so the rules say what they refuse of a
    // mention there, as of the static cell anywhere but as the whole
    // value of a definition (`language/values.md`, `memory.static`).
    if pattern.answer().is_none() && matches!(stands, Stands::Member(..)) {
        let walked = luminus_rules::Typing::part_apart(check, |check| {
            crate::walk::entries::infer(check, value)
        })?;
        check.typing().given_up(walked);
    }
    match (pattern, stands) {
        (Err(name), stands) => check.checker.scope.bind_alias(source.text(name), stands),
        (Ok(fields), Stands::Module(module)) => {
            for entry in fields {
                let entry = source.entry(entry);
                let Some(bound) = source.pattern(entry.value).bare() else {
                    return Err(check.checker.error_found_by(
                        Code::StatementNotAllowedHere,
                        "syntax.md#modules-and-visibility",
                        at_node(entry.value),
                        Message::new(
                            "an entry of a pattern on a module is `name` or `name = other`",
                        ),
                    ));
                };
                let field = entry.name.unwrap_or(bound);
                match module.field(source.text(field)) {
                    (luminus_names::names::Found::Public, Some(stands)) => {
                        check.checker.scope.bind_alias(source.text(bound), stands);
                    }
                    (found, _) => {
                        return Err(luminus_checker_state::resolve::no_field(
                            &mut check.checker,
                            module,
                            field,
                            found,
                        ));
                    }
                }
            }
        }
        // A pattern on a value takes the value apart.
        (Ok(_), _) => return Ok(false),
    }
    Ok(true)
}
