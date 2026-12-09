//! The root module of a build and its `main` (`language/library.md`,
//! `main`): the function the program runs. Which function that is, is one
//! question every gate here asks (`luminus_checker_state`,
//! `main_of_build.rs`), and only its answer names the value of `main`.
//!
//! Its type is one of three, which the rules decide (`Check::main_fits`):
//! any other is LUS6005. A mention of `main` in
//! code that runs, a call included, and `self` inside it, are LUS2041: a
//! second run would get a second `Mask` of the first thread.
//!
//! **What the body is entered under** (`language/library.md`, `main`):
//! the `Mask` of the first thread at `.Top`, what it owes with nothing
//! owed, the whole `Device` of each declared value of type `Pointer(T)`
//! of the module, and the whole `Access` to each cell of static memory of
//! the program, the module's and those of the modules below it
//! (`luminus_names`, `Below::cells`), with the content it starts with,
//! are binders of `main` with no name, after its `effects` (`entered`):
//! nothing makes them, so none can be made twice. A declaration of
//! `main` ahead writes the type of `main`, which is given them too. The rules decide which binders the type of `main` may have
//! (`Check::main_fits`); the checker proposes those the run plays. At
//! each exit of the body, a path that leaves it, the checker asks the
//! search for each token `main` may leave, the `Mask` at `.Top`, the
//! `Obligations` of the first thread owing anything, the whole `Device`
//! at each declared address and the access to each cell of static
//! memory, at any part and content, and the rules end each found there
//! (`Check::left_in_main`), where the function in work is the body of
//! `main` and the token is of a type it may leave (`left`): a cell of
//! static memory that holds a content used once is LUS4006 there. A token
//! none of them takes is left to the count, which refuses it (LUS4001).
//! Where `main` is of none of the three types, nothing is entered under;
//! where the run plays a role of what it is entered under not, LUS1004.
//!
//! Time: the rule's, once a build. A mention costs a comparison of its
//! name. What the body is entered under: a value for each binder, and
//! one for each declared value of the module to tell an address. At each
//! exit, one request of the search for each token `main` may leave.

use crate::calls::written::call_written;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{FunctionWritten, Name, Node};
use luminus_checker_asking::function_drivers::Item;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stopping, Tried};
use luminus_checker_state::holder::HoldsChecker;
pub use luminus_checker_state::main_of_build::MAIN;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::At;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::Value;
use luminus_rules::terms::{Member, Read};

/// Where the statement just checked_block in a root module defines `main`,
/// asks its type.
pub(crate) fn defined(check: &mut Asking<'_, '_>) {
    let Some(main) = check.checker.main_of_build() else {
        return;
    };
    let Some(member) = check
        .checker
        .members
        .own()
        .get(MAIN)
        .and_then(|own| own.member)
    else {
        return;
    };
    let at = luminus_checker_state::checker::name(main.name());
    if let Err(stop) = typed(check, member, at) {
        let ended = luminus_checker_report::blame::open_where_it_ends(check.checker, stop, at);
        luminus_checker_report::blame::blame_ended(check.checker, ended, at);
    }
}

/// Says LUS6005 at `main` where its type is none of the three. The
/// definition stands: what mentions it is checked as written.
fn typed(check: &mut Asking<'_, '_>, member: Member, at: At) -> Stopping<()> {
    let type_ = match check.checker.rules.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ }
            | luminus_rules::terms::Declaration::External { type_, .. },
        ) => type_,
        _ => return Err(luminus_rules::Wrong::malformed().into()),
    };
    let environment = check.checker.rules.writer().environment_now();
    let type_ = check.checker.rules.evaluate(type_, environment)?;
    // The rule of `main` is the rules' (`Check::main_fits`); the walk of
    // the build's copies starts there once its block stands
    // (`build.rs`).
    match check.typing().main_fits(type_) {
        Ok(()) => {}
        Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::WrongMain)) => {
            let place = check.checker.here.place(at);
            check.checker.said.say(luminus_diagnostics::Diagnostic::new(
                Code::WrongMain,
                place,
                Message::new(
                    "`main` is a function of `effects: Effects(.Nil)` that gives `(effects: Effects(_))`, `Exited`, or a `Result` of the two",
                ),
            ));
        }
        Err(refusal) => return Err(refusal.into()),
    }
    Ok(())
}

/// Says LUS2041 where a name is the `main` of a root module, a
/// definition of the file, mentioned in code that runs.
pub(crate) fn mentioned(check: &mut Walking<'_>, name: Name) {
    let written = check.checker.here.statement().text(name);
    if !check.checker.members.is_main_of_build(written)
        || check.checker.rules.count_kept().position_here().erased()
    {
        return;
    }
    let of_file = match luminus_checker_state::resolve::resolve(&check.checker, written, false) {
        luminus_checker_state::resolve::Resolved::Own(_) => true,
        luminus_checker_state::resolve::Resolved::Stands(_) => {
            check.checker.members.names().defines(written)
        }
        luminus_checker_state::resolve::Resolved::Local(_)
        | luminus_checker_state::resolve::Resolved::Root
        | luminus_checker_state::resolve::Resolved::Outside => false,
    };
    if !of_file {
        return;
    }
    let place = check
        .checker
        .here
        .place(luminus_checker_state::checker::name(name));
    check.checker.said.say(luminus_diagnostics::Diagnostic::new(
        Code::MainUsedAsValue,
        place,
        Message::new(
            "`main` runs once: a call of it, or its name as a value in code that runs, would check.checker it again",
        ),
    ));
}

/// Says LUS2041 where `self`, or the label of its function, names the
/// `main` of a root module in code that runs.
pub(crate) fn named_inside(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'_>,
    member: Member,
    at: At,
) {
    let defines_main = check
        .main_of_build()
        .is_some_and(|main| main.value().is_some());
    if !defines_main
        || statement_walk.defining() != Some(member)
        || check.rules.count_kept().position_here().erased()
    {
        return;
    }
    let place = check.here.place(at);
    check.said.say(luminus_diagnostics::Diagnostic::new(
        Code::MainUsedAsValue,
        place,
        Message::new("`main` runs once: `self` inside it would check it again"),
    ));
}

/// Whether a block is the body of `main` of the root module of a build,
/// as the statement in work writes it, whose type is one of the three: a
/// `main` of another type (LUS6005) is given nothing.
pub(crate) fn starts_here(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'_>,
    block: Node,
) -> Stopping<bool> {
    let statement = check.here.statement();
    let Some(value) = check.main_of_build().and_then(|main| main.value()) else {
        return Ok(false);
    };
    match statement.expression(value).function() {
        Some(FunctionWritten::Function { body, .. }) if body == block => {}
        Some(
            FunctionWritten::Function { .. }
            | FunctionWritten::Lambda { .. }
            | FunctionWritten::Type { .. },
        )
        | None => return Ok(false),
    }
    let Some(member) = statement_walk.defining() else {
        return Ok(false);
    };
    let type_ = match check.rules.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ },
        ) => type_,
        _ => return Ok(false),
    };
    let environment = check.rules.writer().environment_now();
    let type_ = check.rules.evaluate(type_, environment)?;
    Ok(check.typing().main_fits(type_).refused_as_none()?.is_some())
}

/// Whether a function of the source is the whole value of `main` of the
/// root module of a build, as the statement in work writes it, or the
/// type a declaration of `main` ahead writes: either is the type of
/// `main`, and is given the same binders.
fn is_main_function(check: &Walking<'_>, function: Node) -> bool {
    let main = check.checker.main_of_build();
    main.and_then(|main| main.value()) == Some(function)
        || check.checker.main_declared_ahead() == Some(function)
}

/// What the body of `main` is entered under, after the binders its
/// function writes: a binder with no name of each type, in the order the
/// rules read them (`Check::main_fits`). None for any other function;
/// LUS1004 where the run plays a role the entry reads not. O(the
/// declared values of the module).
pub(crate) fn entered<'s>(
    check: &mut Walking<'s>,
    function: Node,
    written: impl FnOnce(&mut Walking<'s>) -> Stopping<luminus_rules::Typed>,
) -> Stopping<Vec<Item>> {
    if !is_main_function(check, function) {
        return Ok(Vec::new());
    }
    // A `main` of none of the three types is entered under nothing: its
    // signature as written is read apart and given up, and the rules say
    // whether it is one of them.
    let fits = luminus_checker_state::checker::attempt(check, |check| {
        let typed = written(check)?;
        let type_ = check.typing().value(&typed)?;
        check.typing().given_up(typed);
        let fits = check.typing().main_fits(type_).refused_as_none()?.is_some();
        Ok(Tried::<(), bool>::GivenUp(fits))
    })?;
    if !matches!(fits, Tried::GivenUp(true)) {
        return Ok(Vec::new());
    }
    // The `Mask` and the `Obligations` of the first thread are in scope
    // in every `main` of the three types, a `Device` at each declared
    // address and an `Access` at each cell of static memory: the entry
    // reads the roles of each, LUS1004 where the run plays one not
    // (`language/library.md`, Roles).
    let form = "the entry of `main`";
    for role in [
        Role::FirstThread,
        Role::Bound,
        Role::Mask,
        Role::Obligations,
    ] {
        check
            .checker
            .needed(role, luminus_checker_state::checker::node(function), form)?;
    }
    let addresses = declared_addresses(check)?;
    if !addresses.is_empty() {
        check.checker.needed(
            Role::Device,
            luminus_checker_state::checker::node(function),
            form,
        )?;
    }
    let cells = static_cells(check.checker())?;
    if !cells.is_empty() {
        check.checker.needed(
            Role::Access,
            luminus_checker_state::checker::node(function),
            form,
        )?;
    }
    let mut items = Vec::new();
    let Some(mask) = mask_at_top(&mut check.asking(), function)? else {
        return Ok(items);
    };
    items.push(Item::Stated(function, mask));
    if let Some(owed) = obligations(&mut check.asking(), function, true)? {
        items.push(Item::Stated(function, owed));
    }
    for address in addresses {
        if let Some(device) = whole_device(check, function, address)? {
            items.push(Item::Stated(function, device));
        }
    }
    for cell in cells {
        if let Some(access) = cell_access(check, function, cell, Open::Starts)? {
            items.push(Item::Stated(function, access));
        }
    }
    Ok(items)
}

/// The cells of static memory of the program, each the mention of the
/// member declared one: the module's own, then those of the modules below
/// it. O(the members of the module and the cells below it).
fn static_cells(check: &mut luminus_checker_state::checker::Checker<'_>) -> Stopping<Vec<Value>> {
    let names = check.members.names();
    let cells: Vec<(&std::sync::Arc<luminus_rules::terms::Block>, Member)> = names
        .cells()
        .chain(
            names
                .header()
                .below
                .cells()
                .iter()
                .map(|(block, member)| (block, *member)),
        )
        .collect();
    let mut addresses = Vec::with_capacity(cells.len());
    for (block, member) in cells {
        let address = check
            .computed_value(|check| luminus_checker_state::resolve::member(check, block, member))?;
        addresses.push(address);
    }
    Ok(addresses)
}

/// What the access to a cell of static memory is asked at.
#[derive(Clone, Copy)]
enum Open {
    /// Whole, with the content the cell starts with: what `main` is
    /// entered under.
    Starts,
    /// At any part and any content, which the search finds: what `main`
    /// leaves at an exit.
    Found,
}

/// `Access(T = held, at = cell, content, part)` of a cell of static
/// memory: whole, with the content it starts with, or with both open.
/// None where the address is no cell of static memory.
fn cell_access(
    check: &mut Walking<'_>,
    node: Node,
    cell: Value,
    open: Open,
) -> Stopping<Option<Value>> {
    let Some((held, starts)) = check
        .checker
        .rules
        .converting()
        .cell_of_static_memory(cell)?
    else {
        return Ok(None);
    };
    let Some(former) =
        luminus_checker_asking::library::offered_value(&mut check.asking(), Role::Access)?
    else {
        return Ok(None);
    };
    let mut given = vec![(Some("T"), held), (Some("at"), cell)];
    match open {
        Open::Starts => {
            let content = luminus_checker_tokens::moves::mend::pieces::content(
                &mut check.asking(),
                node,
                held,
                Some(starts),
            )?;
            given.push((Some("content"), content));
        }
        Open::Found => {
            let Some(content) = luminus_checker_asking::library::offered_applied(
                &mut check.asking(),
                Role::Content,
                &[held],
            )?
            else {
                return Ok(None);
            };
            let Some(part) =
                luminus_checker_asking::library::offered_value(&mut check.asking(), Role::Part)?
            else {
                return Ok(None);
            };
            for (name, type_) in [("content", content), ("part", part)] {
                let type_ = check.checker.rules.writing().written_typed(type_)?;
                let expected = check.typing().as_expected(&type_)?;
                let (_, value) = luminus_checker_asking::unify::unknown_at(
                    check.checker(),
                    expected,
                    luminus_checker_state::checker::node(node),
                    luminus_checker_state::unknowns::Purpose::Part,
                )?;
                given.push((Some(name), check.typing().value(&value)?));
            }
        }
    }
    let access = check.computed_value(|check: &mut Walking<'_>| {
        let mut operands = Vec::with_capacity(given.len());
        for (name, value) in &given {
            let part = check.checker.rules.writing().written_typed(*value)?;
            operands.push((*name, Operand::Walked { node, part }));
        }
        call_written(
            check,
            node,
            |check| Ok(check.checker.rules.writing().written_typed(former)?),
            operands,
        )
    })?;
    Ok(Some(access))
}

/// `Mask(first, .Top)`, where the run plays the three.
fn mask_at_top(check: &mut Asking<'_, '_>, node: Node) -> Stopping<Option<Value>> {
    let (Some(first), Some(bound)) = (
        luminus_checker_asking::library::offered_value(check, Role::FirstThread)?,
        luminus_checker_asking::library::offered_value(check, Role::Bound)?,
    ) else {
        return Ok(None);
    };
    let top = luminus_rules::enumerations::BoundForm::Top.number();
    let Some(top) = luminus_checker_asking::unify::constructor_fields(check, bound, top, &[])?
        .and_then(|at| at.value)
    else {
        return Ok(None);
    };
    let _ = node;
    luminus_checker_asking::library::offered_applied(check, Role::Mask, &[first, top])
}

/// `Obligations(first, owed)`: with nothing owed where `nothing`, and
/// else owing an unknown the search finds.
fn obligations(check: &mut Asking<'_, '_>, node: Node, nothing: bool) -> Stopping<Option<Value>> {
    let (Some(former), Some(first)) = (
        luminus_checker_asking::library::offered_value(check, Role::Obligations)?,
        luminus_checker_asking::library::offered_value(check, Role::FirstThread)?,
    ) else {
        return Ok(None);
    };
    let Some(declared) = check.typing().type_of_value(former)? else {
        return Ok(None);
    };
    let mut telescope = check.checker.rules.converting().telescope(declared)?;
    luminus_checker_asking::unify::give_fitted(check, &mut telescope, first)?;
    let list = check.checker.rules.converting().parameter(&telescope)?;
    let owed = if nothing {
        let empty = luminus_rules::enumerations::ListForm::Nil.number();
        match luminus_checker_asking::unify::constructor_fields(check, list, empty, &[])?
            .and_then(|at| at.value)
        {
            Some(empty) => empty,
            None => return Ok(None),
        }
    } else {
        let list = check.checker.rules.writing().written_typed(list)?;
        let expected = check.typing().as_expected(&list)?;
        let (_, owed) = luminus_checker_asking::unify::unknown_at(
            check.checker(),
            expected,
            luminus_checker_state::checker::node(node),
            luminus_checker_state::unknowns::Purpose::Part,
        )?;
        check.typing().value(&owed)?
    };
    luminus_checker_asking::library::offered_applied(check, Role::Obligations, &[first, owed])
}

/// The declared values of the module of type `Pointer(T)`, each an
/// address the linker gives, as values with `T`, in the order of their
/// names.
/// O(the members of the module).
fn declared_addresses<'s>(check: &mut Walking<'s>) -> Stopping<Vec<(Value, Value)>> {
    let names = check.checker.members.names();
    let mut addresses = Vec::new();
    for named in names.entries().values() {
        let luminus_names::names::Stands::Member(block, member) = &named.stands else {
            continue;
        };
        if !block
            .declaration(*member)
            .and_then(luminus_rules::terms::Declaration::external)
            .is_some()
        {
            continue;
        }
        // Whether it is an address is asked in an attempt given up: the
        // mention of a declared function may be one its role refuses
        // there, as `static` is, and the program wrote none.
        let address = |check: &mut Walking<'s>| {
            check.computed_value(|check| {
                luminus_checker_state::resolve::member(&mut check.checker, block, *member)
            })
        };
        let is_address = luminus_checker_state::checker::attempt(check, |check| {
            let address = address(check)?;
            Ok(Tried::<(), bool>::GivenUp(
                pointee(&mut check.checker.rules, address)?.is_some(),
            ))
        })?;
        if !matches!(is_address, Tried::GivenUp(true)) {
            continue;
        }
        let address = address(check)?;
        if let Some(pointee) = pointee(&mut check.checker.rules, address)? {
            addresses.push((address, pointee));
        }
    }
    Ok(addresses)
}

/// The type a value of type `Pointer(T)` points to; none for a value of
/// any other type.
fn pointee(rules: &mut luminus_rules::Check<'_>, value: Value) -> Stopping<Option<Value>> {
    let Some(type_) = rules.typing().type_of_value(value)? else {
        return Ok(None);
    };
    Ok(match rules.converting().known_applied(type_)? {
        Some((
            luminus_rules::terms::Known::Former {
                memory: Some(luminus_rules::terms::Memory::Pointer),
                ..
            },
            pointee,
        )) => match pointee[..] {
            [pointee] => Some(pointee),
            _ => None,
        },
        _ => None,
    })
}

/// The whole `Device` at a declared address of type `Pointer(held)`:
/// `Device(T = held, at = address)`, its part left to the call, the whole
/// by its default.
fn whole_device(
    check: &mut Walking<'_>,
    node: Node,
    (address, held): (Value, Value),
) -> Stopping<Option<Value>> {
    let Some(former) =
        luminus_checker_asking::library::offered_value(&mut check.asking(), Role::Device)?
    else {
        return Ok(None);
    };
    let device = check.computed_value(|check: &mut Walking<'_>| {
        let held = check.checker.rules.writing().written_typed(held)?;
        let at = check.checker.rules.writing().written_typed(address)?;
        call_written(
            check,
            node,
            |check| Ok(check.checker.rules.writing().written_typed(former)?),
            vec![
                (Some("T"), Operand::Walked { node, part: held }),
                (Some("at"), Operand::Walked { node, part: at }),
            ],
        )
    })?;
    Ok(Some(device))
}

/// At an exit of the body of `main`: what is left of what it was entered
/// under, each token found by the search and ended by the rules
/// (`Check::left_in_main`): the `Mask` at `.Top`, the `Obligations` of the
/// first thread owing anything, and the whole `Device` at each declared
/// address. A token none answers is left to the count.
// tidy(forces_wait paths_meet): an exit of the body of `main` is a path of the end of its body
// tidy(decides unify_fit): the fit of the token found for what `main` may leave, which solves what
// the first thread owes before the rules take the token
pub(crate) fn left(check: &mut Walking<'_>, node: Node) -> Stopping<()> {
    let addresses = declared_addresses(check)?;
    let mut asked: Vec<Asked> = vec![Asked::Mask, Asked::Obligations];
    asked.extend(addresses.into_iter().map(Asked::Device));
    asked.extend(static_cells(check.checker())?.into_iter().map(Asked::Cell));
    for asked in asked {
        let found = luminus_checker_state::checker::attempt(check, |check| {
            let type_ = match asked {
                Asked::Mask => mask_at_top(&mut check.asking(), node)?,
                Asked::Obligations => obligations(&mut check.asking(), node, false)?,
                Asked::Device(address) => whole_device(check, node, address)?,
                Asked::Cell(cell) => cell_access(check, node, cell, Open::Found)?,
            };
            let Some(type_) = type_ else {
                return Ok(Tried::GivenUp(()));
            };
            let Some(held) = luminus_checker_tokens::search::answer(
                &mut check.tokens(),
                (
                    node,
                    luminus_checker_tokens::waits::stages::Boundary::paths_meet(),
                ),
                type_,
                (None, &[]),
            )?
            else {
                return Ok(Tried::GivenUp(()));
            };
            // What the type asked left open, what the thread owes, is what
            // the token found says.
            luminus_checker_asking::unify::fit(&mut check.asking(), held.type_, type_)?;
            let token = luminus_rules::Typing::part_apart(check, |check| {
                luminus_checker_tokens::moves::written(&mut check.tokens(), &held)
            })?;
            Ok(Tried::Kept(token))
        })?;
        if let Tried::Kept(token) = found {
            // A cell of static memory ends with the program, as a cell
            // ends: a content used once cannot.
            match check.typing().left_in_main(token) {
                Ok(()) => {}
                Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::NotForgettable)) => {
                    return Err(check.checker.error_found_by(
                        Code::CellCannotDie,
                        "library.md#main",
                        luminus_checker_state::checker::node(node),
                        Message::new(
                            "a cell of static memory holds a value used once where `main` ends: move it out first",
                        ),
                    ));
                }
                Err(refusal) => return Err(refusal.into()),
            }
        }
    }
    Ok(())
}

/// A token `main` may leave, which `left` asks the search for.
#[derive(Clone, Copy)]
enum Asked {
    Mask,
    Obligations,
    Device((Value, Value)),
    Cell(Value),
}

/// Whether a path that leaves to `depth` of the scope leaves the body of
/// `main`.
pub(crate) fn leaves_main(
    statement_walk: &crate::walk::statement::StatementWalk<'_>,
    depth: usize,
) -> bool {
    statement_walk.main_body().is_some_and(|body| depth <= body)
}
