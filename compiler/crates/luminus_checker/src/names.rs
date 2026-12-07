//! A name that stands alone: a binder in scope, a name of the block in
//! work, a name of the file or of the prelude (`mention`); the member a
//! name or a path stands for (`named_member`); and the name of a function
//! standing unapplied where a function is expected (`unapplied`). A name
//! of a binder standing unapplied is checked as it stands.
//!
//! Time: one lookup of the name in each scope it is read in, and for a
//! name standing unapplied, O(the binders of its type).

use crate::calls::written::{call_written, given_back};
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_report::blame::text;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::resolve::{Resolved, bare, close_in_scope, resolve, untyped};
use luminus_checker_state::roles::own;
use luminus_checker_tokens::call::checked::{checked, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Stands;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::Member;
use luminus_rules::{Expected, Fresh, Refusal, Typed};

/// The member `self` names inside a function a block binds that is a
/// member of its own, with the binders it is applied to first.
pub(crate) fn self_with_closed(
    check: &Walking<'_>,
) -> Stopping<(
    Member,
    Vec<luminus_checker_unification::function_drivers::Item>,
)> {
    check
        .checker
        .scope
        .self_value()
        .zip(check.statement_walk.self_value_closed().cloned())
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The member a name or a path stands for, read with nothing written;
/// none for a binder, a member of the block in work and any other form.
pub(crate) fn named_member<'s>(
    check: &mut Checker<'s>,
    node: Node,
) -> Stopping<Option<(&'s std::sync::Arc<luminus_rules::terms::Block>, Member)>> {
    let statement = check.here.statement();
    let Some((head, fields)) = statement.path(node) else {
        return Ok(None);
    };
    if fields.is_empty() {
        let written = check.here.statement().text(head);
        return Ok(luminus_checker_state::resolve::member_named(check, written));
    }
    Ok(
        match luminus_checker_state::resolve::path(check, head, &fields)? {
            Some((Stands::Member(block, member), taken)) if taken == fields.len() => {
                Some((block, *member))
            }
            _ => None,
        },
    )
}

/// A name of a function standing unapplied where a function is expected
/// (`language/values.md`, A name standing unapplied): the lambda over
/// the binders of the type expected that calls it with every argument,
/// a call written in the order of the function's binders and read as
/// any call (`language/syntax.md`, Application): a binder of the type
/// expected is the entry of the function's binder of its name
/// (`luminus_checker_tokens`, `called.rs`, `binder_names`), whatever its
/// place or whether either writes a default; the written ones whose name
/// the function has not fill, in the order of the type expected, the
/// written binders no name took (`call_written`), as
/// `Accessible(Less, m)` gives `small` and `big` to `a` and `b`; one with
/// a default whose name the function has not is no entry and stays in
/// scope, as Agda leaves a hidden binder it inserts (`Rules/Term.hs`,
/// `tryInsertHiddenLambda`).
/// Lean keys a named argument by the callee's binder the same way
/// (`Elab/App.lean`, `addEtaArg`). A binder of the function none fills
/// is found as at any call. It gives back what the call gives at the
/// result expected (`given_back`). The function of an operation of the
/// prelude whose operands are of a number of the table is the definition
/// the table gives there (`Accessible(Less, m)` with `m: Natural` is
/// `Accessible(NaturalLess, m)`), and waits where the type of its first
/// operand does. None where the name is checked as any other: its type
/// writes no default, or no function is expected.
///
/// Time: O(the binders of the type expected times those of the
/// function), the names compared, beside the call.
// tidy(decides unify_fit): a fit tried and given up: whether a name stands for the function
// expected
pub(crate) fn unapplied<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (block, member): (&'s std::sync::Arc<luminus_rules::terms::Block>, Member),
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let wanted = expected.type_();
    if check.checker.rules.converting().waits_on(wanted)?.is_some()
        || check
            .checker
            .rules
            .converting()
            .settled_head(wanted)?
            .function_type()
            .is_none()
    {
        return Ok(None);
    }
    let telescope = check.checker.rules.converting().telescope(wanted)?;
    let mut signs = check.checker.rules.converting().signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    // The function the name stands for at the type of the operands.
    let mut callee = (block, member);
    let mut redirected = false;
    if let Some(operation) = luminus_checker_state::operations::operation_of_member(
        &mut check.checker.members,
        block,
        member,
    ) && !signs.is_empty()
    {
        let first = check.checker.rules.converting().parameter(&telescope)?;
        if let Some(on) = check.checker.rules.converting().waits_on(first)? {
            let step = Step::Check { node, expected };
            return postpone(check, step, Some(expected), on, at_node(node)).map(Some);
        }
        if let Some(found) =
            crate::operators::operation::at_number(&mut check.searching(), operation, first)?
        {
            callee = found;
            redirected = true;
        }
    }
    let (block, member) = callee;
    // A function whose type fits the type expected as it stands is the
    // name itself; any other is called by the lambda.
    let target = check.checker.rules.import(block, member);
    let declared = check.typing().declared_type_of(target)?;
    if check
        .checker
        .rules
        .converting()
        .settled_head(declared)?
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    // Whether it fits is read, and what fitting did is taken back.
    let fits = match luminus_checker_state::checker::attempt(check, |check| {
        Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
            luminus_checker_unification::unify::fit(&mut check.asking(), declared, wanted),
        ))
    })? {
        luminus_checker_state::checker::Tried::GivenUp(fits) => fits,
        luminus_checker_state::checker::Tried::Kept(()) => Ok(()),
    };
    // A function of another kind than the one expected is no function
    // of the type expected, called or not.
    let own = check.checker.rules.converting().telescope(declared)?;
    let one = check
        .checker
        .rules
        .converting()
        .telescope_kind(&own)
        .refused_as_none()?;
    let other = check
        .checker
        .rules
        .converting()
        .telescope_kind(&telescope)
        .refused_as_none()?;
    let same_kind = one.is_some() && one == other;
    if !matches!(fits, Err(Refusal::Wrong(_) | Refusal::Differs(..))) || !same_kind {
        if !redirected {
            return Ok(None);
        }
        let function = luminus_checker_state::resolve::member(&mut check.checker, block, member)?;
        stand_at(check.tokens().checker, at_node(node));
        return checked(&mut check.tokens(), node, function, expected).map(Some);
    }
    // The lambda over the binders of the type expected, which calls the
    // function: it states no kind, and takes that of the type expected.
    let depth = check.checker.scope.entries().len();
    let lambda = luminus_checker_unification::function_drivers::function_driven(
        check,
        (expected, None),
        None,
        signs.len(),
        |_, _| None,
        |check, _, local, mark| {
            check.checker.scope.enter_marked(None, local, mark);
            stand_at(check.tokens().checker, at_node(node));
        },
        |check, _, result| {
            // Its binders are the entries of the scope from `depth` on.
            let locals: Vec<luminus_rules::Local> = check.checker.scope.entries()[depth..]
                .iter()
                .map(|entry| entry.local)
                .collect();
            luminus_checker_tokens::in_front::body(check, (result, None), |check| {
                let began = check.checker.rules.counting().began();
                let function =
                    luminus_checker_state::resolve::member(&mut check.checker, block, member)?;
                // A binder is the entry of the callee's binder of its
                // name; a written one whose name the callee has not
                // fills the next written binder no name took
                // (`call_written`); one with a default whose name the
                // callee has not stays in scope. The callee's binders
                // none fills are found as at any call: a token by the
                // search, among the binders in scope.
                let own = check
                    .checker
                    .rules
                    .converting()
                    .telescope(function.type_())?;
                let own = check.checker.rules.converting().signature(&own)?;
                let names =
                    luminus_checker_tokens::call::called::binder_names(check, &function, &own)?;
                let mut operands = Vec::new();
                for (local, sign) in locals.into_iter().zip(&signs) {
                    let name = sign.name.as_deref();
                    let named = name.is_some_and(|name| names.contains(&Some(name)));
                    if sign.asked != luminus_rules::Asked::Written && !named {
                        continue;
                    }
                    let part = luminus_rules::Typing::part_apart(check, |check| {
                        check.typing().variable(Fresh::NEW, local)
                    })?;
                    operands.push((name, Operand::Walked { node, part }));
                }
                let called = call_written(check, node, function, operands)?;
                given_back(check, node, (began, called), result)
            })
        },
    );
    lambda.map(Some)
}

/// A name that stands alone: a binder in scope, a name of the block in
/// work, a name of the file that an earlier statement brought, or a
/// `public` name of the prelude (`luminus_checker_state`, `resolve.rs`).
pub(crate) fn mention<'s>(check: &mut Walking<'s>, node: Node, name: Name) -> Stopping<Typed> {
    let written = check.checker.here.statement().text(name);
    // A name of the expected type of a role is a role (`luminus_checker_state`, `roles.rs`).
    if check.role_read.is_read() && check.checker.scope.find(written).is_none() {
        return crate::definitions::expected_types::mention_in_text(
            &mut check.checker,
            &mut check.role_read,
            written,
        );
    }
    if crate::loops::in_work::loop_named(check, written).is_some() {
        return Err(crate::loops::jumps::misplaced_name(
            check.checker(),
            node,
            &[],
        ));
    }
    if let Some(join) = crate::paths::labels::label_join(check, written) {
        return Ok(check.typing().variable(Fresh::NEW, join)?);
    }
    // The label of the function of the definition in work names the
    // definition, as `self` does there, where no binder hides it.
    if let Some((label, member)) = check.statement_walk.self_label()
        && label == written
        && check.checker.scope.find(written).is_none()
    {
        crate::definitions::root_module::named_inside(
            &mut check.checker,
            &mut check.statement_walk,
            member,
            at_name(name),
        );
        if check.statement_walk.self_value_closed().is_some() {
            let (member, closed) = self_with_closed(check)?;
            let subject = check.checker.rules.counting().subject();
            return crate::definitions::local::member_at(
                check,
                node,
                (member, &closed),
                None,
                subject,
            );
        }
        return own(&mut check.checker, member);
    }
    // The label of a `type` being written names it, as `Self` does.
    if let Some(label) = crate::definitions::local::label(check, written) {
        let subject = check.checker.rules.counting().subject();
        let closed = label.closed.unwrap_or_default();
        return crate::definitions::local::member_at(
            check,
            node,
            (label.former, &closed),
            None,
            subject,
        );
    }
    match crate::definitions::local::find(check, written).map(|local| local.former) {
        Some(true) => {
            let subject = check.checker.rules.counting().subject();
            return crate::definitions::local::called(check, node, written, None, subject);
        }
        Some(false) => {
            return Err(crate::definitions::local::not_called(
                &mut check.checker,
                name,
            ));
        }
        None => {}
    }
    crate::definitions::root_module::mentioned(check, name);
    let stands = match resolve(&check.checker, written, false) {
        Resolved::Local(local) => {
            // A token of the scope around a lambda is read through its
            // environment (`environment.rs`).
            if let Some(typed) = crate::functions::environment::named(check, local)? {
                return Ok(typed);
            }
            // A local with an address is read through its cell.
            if let Some(cell) = crate::places::cells::cell_of(&check.cells, local) {
                return crate::places::cells::read(check, node, local, cell);
            }
            // A record whose fields were written, used whole.
            return crate::places::records::used_whole(check, node, written, local);
        }
        Resolved::Own(Some(member)) => return own(&mut check.checker, member),
        Resolved::Own(None) => return Err(untyped(&mut check.checker.here, written, None)),
        Resolved::Stands(stands) => Some(stands),
        Resolved::Root | Resolved::Outside => bare(&check.checker.members, written),
    };
    match stands {
        Some(Stands::Member(block, member)) => {
            luminus_checker_state::resolve::member(&mut check.checker, block, *member)
        }
        Some(Stands::Failed(failure)) => {
            Err(untyped(&mut check.checker.here, written, Some(failure)))
        }
        Some(Stands::Module(_)) => Err(check.checker.error(
            Code::ModuleWhereValueIsAsked,
            at_name(name),
            Message::new("a module has no type: bind it, or reach a field"),
        )),
        None if check.checker.members.program().is_root(written) => Err(check.checker.error(
            Code::ModuleWhereValueIsAsked,
            at_name(name),
            Message::new("a root is only the head of a path"),
        )),
        None => Err(unknown_name(&mut check.checker, name)),
    }
}

/// A name no scope binds (LUS1004), with the names in scope close to it.
pub(crate) fn unknown_name(run: &mut Checker<'_>, name: Name) -> Stop {
    let written = run.here.statement().text(name);
    let close = close_in_scope(run, written);
    let message = if close.is_empty() {
        Message::new("no `{name}` is in scope here")
    } else {
        Message::new("no `{name}` is in scope here; close to it: {close}").with(
            "close",
            Named::List(close.into_iter().map(Named::Text).collect()),
        )
    };
    run.error_found_by(
        Code::UnknownName,
        "syntax.md#modules-and-visibility",
        at_name(name),
        message.with("name", text(written)),
    )
}
