//! What a name and a path of the source stand for
//! (`language/syntax.md`, Modules and visibility).
//!
//! A name is looked for in the scopes around it, innermost first: the
//! locals and the names a block binds to a module or to a field of one,
//! the names of the block in work, the names of the file that a
//! statement before this one brought, a root where the name is the head
//! of a path, and last the modules whose `public` names are bare in the
//! file, each looked in and none copied (rustc's resolver reads its
//! prelude the same way, as the last scope, `rustc_resolve`,
//! `visit_scopes`). Each is one lookup, O(1) expected.
//!
//! A path through a root is the text of the path, one lookup for each
//! step, in the table whoever orders the run filled before any file was
//! checked; a step on a module is one lookup in the module. So a path
//! costs the steps written, and a module is never a term: the walk gets
//! the member the path ends in.
//!
//! A definition, or a binding of a block, whose value is nothing but a
//! path that ends in a module or in a member of another module binds
//! its name to that module or to that member (`stands_for`): no member
//! is made and nothing unfolds, so a type exported again is the type.
//!
//! The label of the function of a definition names the definition anywhere
//! in its body, a lambda included, as `self` does where no function is
//! written inside it (`CheckerState::self_label`). A name a block binds to
//! a module or to a member is no local: it is kept beside the scope
//! (`CheckerState::bind_alias`).

use std::sync::Arc;

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_reduced::{Expression, Name, Node, Postfix};
use luminus_rules::terms::{Block, Member};
use luminus_rules::{Fresh, Typed, Value};

use crate::checker::{Checker, CheckerState, Stop, Stopping, name as at_name, node as at_node};
use luminus_names::names::{Failure, Found, Module, Names, Program, Reached, Slot, Stands};

/// What a name stands for where it is written.
pub enum Resolved<'s> {
    /// A binder in scope: its local.
    Local(Value),
    /// A member of the block in work; none where its definition failed.
    Own(Option<Member>),
    /// A name of the file, or one a block binds to a module or a field.
    Stands(&'s Stands),
    /// A root, at the head of a path.
    Root,
    /// No scope of the file binds it.
    Outside,
}

/// Looks a name up in the scopes of the file. `head` says the name is
/// followed by a field, so that a root is read.
pub fn resolve<'s>(run: &CheckerState<'s>, written: &'s str, head: bool) -> Resolved<'s> {
    if let Some(stands) = run.alias(written) {
        return Resolved::Stands(stands);
    }
    if let Some(entry) = run.find(written) {
        return Resolved::Local(entry.local);
    }
    let now = run.statement_index;
    if let Some(own) = run.own.get(written).filter(|own| own.statement < now) {
        return Resolved::Own(own.member);
    }
    let names: &'s Names = run.names;
    if let Some(stands) = luminus_names::outside::name(names, written, now) {
        return Resolved::Stands(stands);
    }
    if head && luminus_names::outside::root(run.program, written) {
        return Resolved::Root;
    }
    Resolved::Outside
}

/// A name no scope of the file binds, in the modules whose `public`
/// names are bare in it.
pub fn bare<'s>(run: &mut CheckerState<'s>, written: &'s str) -> Option<&'s Stands> {
    let names: &'s Names = run.names;
    for module in &names.header().bare {
        if let (Found::Public, Some(stands)) = module.field(written) {
            return Some(stands);
        }
    }
    None
}

/// The member of another block a name stands for, read with nothing
/// written: none for a binder, a member of the block in work, a module
/// and a name nothing binds.
pub fn member_named<'s>(
    run: &mut CheckerState<'s>,
    written: &'s str,
) -> Option<(&'s Arc<Block>, Member)> {
    let stands = match resolve(run, written, false) {
        Resolved::Stands(stands) => stands,
        Resolved::Root | Resolved::Outside => bare(run, written)?,
        Resolved::Local(_) | Resolved::Own(_) => return None,
    };
    match stands {
        Stands::Member(block, member) => Some((block, *member)),
        Stands::Module(_) | Stands::Failed(_) => None,
    }
}

/// A mention of a member of another block, with its type.
pub fn member<'s>(
    check: &mut Checker<'s>,
    block: &'s Arc<Block>,
    member: Member,
) -> Stopping<Typed> {
    let target = check.rules.import(block, member);
    Ok(check.mention(Fresh::NEW, target)?)
}

/// What is said of a module or a root that stands where a value is
/// asked (LUS1010).
pub fn no_value(check: &mut Checker<'_>, at: Node) -> Stop {
    check.state.error(
        Code::ModuleWhereValueIsAsked,
        at_node(at),
        Message::new("a module has no type: bind it, or reach a field"),
    )
}

/// The name of the file a definition failed in is mentioned: what
/// mentions it is listed as not checked.
pub fn untyped<'s>(
    run: &mut CheckerState<'s>,
    written: &'s str,
    failure: Option<&Failure>,
) -> Stop {
    mentioned(run, written, failure);
    Stop::Reported
}

/// The name of the file a definition failed in is mentioned, where the
/// walk goes on past it (`untyped`).
pub fn mentioned<'s>(run: &mut CheckerState<'s>, written: &'s str, failure: Option<&Failure>) {
    run.statement_facts
        .mentions_untyped
        .get_or_insert_with(|| (written, failure.cloned()));
}

/// Where a path stands before its next step.
enum Standing<'s> {
    /// Under a root: the text of the path so far.
    Root(String),
    Module(&'s Arc<Module>),
}

/// Follows the steps of a path from a root or a module, for as long as
/// it stands on a root, a folder or a module. The answer is what it
/// came to and how many steps it took: a module where the steps ran
/// out, or what a field of a module stands for. O(the steps taken).
fn through<'s>(
    check: &mut Checker<'s>,
    head: Name,
    start: Option<&'s Arc<Module>>,
    steps: &[Name],
) -> Stopping<(&'s Stands, usize)> {
    let run = &mut check.state;
    let statement = run.statement;
    let mut standing = match start {
        Some(module) => Standing::Module(module),
        None => Standing::Root(statement.text(head).to_owned()),
    };
    // What a path that ends on a module stands for is that module, as
    // the name that reached it holds it.
    let mut reached: Option<&'s Stands> = None;
    let mut taken = 0;
    loop {
        let step = steps.get(taken).copied();
        match standing {
            Standing::Root(mut path) => {
                let Some(step) = step else {
                    return Err(run.error(
                        Code::ModuleWhereValueIsAsked,
                        at_name(steps.last().copied().unwrap_or(head)),
                        Message::new("a root or a folder is only the head of a path"),
                    ));
                };
                taken += 1;
                path.push('.');
                path.push_str(statement.text(step));
                let program: &'s Program = run.program;
                standing = match luminus_names::outside::path(program, &path) {
                    Some(Reached::Folder) => Standing::Root(path),
                    Some(Reached::File(file)) => match program.module(file) {
                        Some(module) => {
                            reached = Some(module);
                            Standing::Module(module.module())
                        }
                        None => return Err(not_loaded(run, step)),
                    },
                    None => return Err(not_loaded(run, step)),
                };
            }
            Standing::Module(module) => {
                let Some(step) = step else {
                    return match reached {
                        Some(stands) => Ok((stands, taken)),
                        None => Err(luminus_rules::Wrong::malformed().into()),
                    };
                };
                taken += 1;
                let written = statement.text(step);
                match module.field(written) {
                    (Found::Public, Some(stands @ Stands::Module(inner))) => {
                        reached = Some(stands);
                        standing = Standing::Module(inner);
                    }
                    // A member, or a definition that failed, which whoever
                    // reads it says.
                    (Found::Public, Some(stands)) => return Ok((stands, taken)),
                    (found, _) => return Err(no_field(run, module, step, found)),
                }
            }
        }
    }
}

/// A path the order of the run did not read: the scan of the file and
/// the walk disagree on what hides a root.
fn not_loaded(run: &mut CheckerState<'_>, step: Name) -> Stop {
    run.error(
        Code::CompilerFault,
        at_name(step),
        Message::new("the run did not load the module this path reaches"),
    )
}

/// What is said of a name asked of a module that is no `public` name of
/// it: LUS1005 where the module has it, LUS2011 with the closest field
/// where it has not.
pub fn no_field(
    run: &mut CheckerState<'_>,
    module: &Arc<Module>,
    name: Name,
    found: Found,
) -> Stop {
    let written = run.statement.text(name);
    let named = |text: &str| Named::Text(text.to_owned());
    if found == Found::Private {
        return run.error_found_by(
            Code::NameNotPublic,
            "syntax.md#modules-and-visibility",
            at_name(name),
            Message::new("`{name}` of `{module}` is not `public`")
                .with("name", named(written))
                .with("module", named(module.name())),
        );
    }
    let message = match close(written, module.fields(), 1).first() {
        Some(closest) => Message::new("`{module}` has no `{name}`; it has `{closest}`")
            .with("closest", named(closest)),
        None => Message::new("`{module}` has no `{name}`"),
    };
    run.error_found_by(
        Code::NoSuchField,
        "syntax.md#modules-and-visibility",
        at_name(name),
        message
            .with("name", named(written))
            .with("module", named(module.name())),
    )
}

/// The name at the head of a node that is nothing but a path, and the
/// names of its steps: `name`, or `name.step.step`.
fn path_of(run: &CheckerState<'_>, node: Node) -> Option<(Name, Vec<Name>)> {
    let statement = run.statement;
    match statement.expression(node) {
        Expression::Name(name) => Some((name, Vec::new())),
        Expression::Operand { primary, postfixes } => {
            let Expression::Name(name) = statement.expression(primary) else {
                return None;
            };
            let mut steps = Vec::new();
            for postfix in postfixes {
                match statement.postfix(postfix) {
                    Postfix::Field(step) => steps.push(step),
                    Postfix::Call(_)
                    | Postfix::Dereference
                    | Postfix::Pointer
                    | Postfix::Break
                    | Postfix::Index(_)
                    | Postfix::Constructor
                    | Postfix::Error => return None,
                }
            }
            Some((name, steps))
        }
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    }
}

/// What a name at the head of an operand comes to through the fields
/// that follow it, where the name is a root or a module: what the path
/// stands for, and how many of the fields it took. None where the name
/// is a value, whose fields are projections.
pub fn path<'s>(
    check: &mut Checker<'s>,
    head: Name,
    fields: &[Name],
) -> Stopping<Option<(&'s Stands, usize)>> {
    let run = &check.state;
    let written = run.statement.text(head);
    let start = match resolve(run, written, !fields.is_empty()) {
        Resolved::Stands(stands @ Stands::Module(_)) => Some(stands),
        Resolved::Root => None,
        Resolved::Outside if !fields.is_empty() => match bare(&mut check.state, written) {
            Some(stands @ Stands::Module(_)) => Some(stands),
            _ => return Ok(None),
        },
        Resolved::Local(_) | Resolved::Own(_) | Resolved::Stands(_) | Resolved::Outside => {
            return Ok(None);
        }
    };
    match start {
        Some(stands) if fields.is_empty() => Ok(Some((stands, 0))),
        Some(stands) => through(check, head, Some(stands.module()), fields).map(Some),
        None => through(check, head, None, fields).map(Some),
    }
}

/// What the value of a definition or of a binding stands for, where it
/// is nothing but a path that ends in a module or in a member of
/// another module: the name it is bound to is then that module or that
/// member. None for any other value, which is checked_block as a value.
pub fn stands_for<'s>(check: &mut Checker<'s>, value: Node) -> Stopping<Option<&'s Stands>> {
    let run = &check.state;
    let Some((head, steps)) = path_of(run, value) else {
        return Ok(None);
    };
    let written = run.statement.text(head);
    let of_another = |run: &CheckerState<'s>, stands: &Stands| match stands {
        Stands::Member(block, _) => run.home(Some(block)).is_some(),
        Stands::Module(_) => true,
        Stands::Failed(_) => false,
    };
    if steps.is_empty() {
        let stands = match resolve(run, written, false) {
            Resolved::Stands(stands) => Some(stands),
            Resolved::Outside => bare(&mut check.state, written),
            Resolved::Local(_) | Resolved::Own(_) | Resolved::Root => None,
        };
        return Ok(stands.filter(|stands| of_another(&check.state, stands)));
    }
    match path(check, head, &steps)? {
        Some((stands, taken)) if taken == steps.len() => Ok(Some(stands)),
        _ => Ok(None),
    }
}

/// Up to `most` of the names that are close to one written, the closest
/// first: within a third of its length in edits, and one edit at least
/// allowed. O(the names times the length of the name), paid where an
/// error is written and nowhere else.
pub(crate) fn close<'a>(
    written: &str,
    names: impl Iterator<Item = &'a str>,
    most: usize,
) -> Vec<&'a str> {
    let allowed = (written.len() / 3).max(1);
    let mut found: Vec<(usize, &str)> = names
        .filter(|name| name.len().abs_diff(written.len()) <= allowed)
        .filter_map(|name| {
            let distance = edits(written.as_bytes(), name.as_bytes());
            (distance <= allowed && distance > 0).then_some((distance, name))
        })
        .collect();
    found.sort_unstable();
    found.dedup();
    found.into_iter().take(most).map(|(_, name)| name).collect()
}

/// The edits between two names: insertions, deletions and replacements
/// of one byte (Levenshtein), in one row. O(the product of the lengths).
fn edits(left: &[u8], right: &[u8]) -> usize {
    let mut row: Vec<usize> = (0..=right.len()).collect();
    for (i, a) in left.iter().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, b) in right.iter().enumerate() {
            let above = row[j + 1];
            row[j + 1] = if a == b {
                diagonal
            } else {
                1 + diagonal.min(above).min(row[j])
            };
            diagonal = above;
        }
    }
    row[right.len()]
}

/// The names in scope where an unknown name stands that are close to
/// it: the locals, the names of the block and of the file, the roots
/// aside, and the bare names of the prelude.
pub fn close_in_scope(run: &CheckerState<'_>, written: &str) -> Vec<String> {
    let now = run.statement_index;
    let locals = run.scope.iter().filter_map(|entry| entry.name);
    let own = run
        .own
        .iter()
        .filter(|(_, own)| own.statement < now)
        .map(|(name, _)| *name);
    let file = run
        .names
        .entries()
        .iter()
        .filter(|(_, named)| named.statement < now)
        .map(|(name, _)| name.as_str());
    let outside = run
        .names
        .header()
        .bare
        .iter()
        .flat_map(|module| module.fields());
    close(written, locals.chain(own).chain(file).chain(outside), 3)
        .into_iter()
        .map(str::to_owned)
        .collect()
}

/// An instance the table holds: a member of a block admitted, or of the
/// block in work where the block is none.
pub(crate) type Instanced<'s> = (
    Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
    luminus_rules::terms::Member,
);

/// What the table holds at a slot.
pub enum InTable<'s> {
    /// The instance: a member of a block admitted, or of the block in
    /// work.
    Declared(
        Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
        luminus_rules::terms::Member,
    ),
    /// None, where an instance whose type failed, which has no slot, may
    /// be the one: what asked rests on that definition, of the block in
    /// work where it has no `Failure`.
    RestsOn(&'s str, Option<&'s luminus_names::names::Failure>),
    Absent,
}

impl<'s> crate::checker::CheckerState<'s> {
    /// The block a key names by its address, of the file or of another
    /// module; none for zero, the block in work. O(1) expected.
    pub fn block_at(
        &self,
        address: usize,
    ) -> Option<&'s std::sync::Arc<luminus_rules::terms::Block>> {
        let names: &'s luminus_names::names::Names = self.names;
        let program: &'s luminus_names::names::Program = self.program;
        let names = match names.order().contains_key(&address) {
            true => names,
            false => program.home(address)?.names(),
        };
        let place = *names.order().get(&address)?;
        names.blocks().get(place as usize)
    }

    /// The instance at a slot (`language/tokens.md`, The table of
    /// instances). Only the module of the trait or of the former may
    /// declare it (`luminus_checker`, `definition.rs`, `state_instance`), and the one of the
    /// two that reaches the other is the only one that can name both, so
    /// the slot is read in the block in work, the file, and the modules of
    /// the two: no other module may hold it. A failed instance with a type
    /// keeps its slot, its member assumed at its declared type, so no
    /// other instance takes its place. O(1) expected: three lookups.
    pub fn instance(&self, slot: Slot) -> InTable<'s> {
        if let Some((_, member)) = self.instances_in_work.iter().find(|(at, _)| *at == slot) {
            return InTable::Declared(None, *member);
        }
        let names: &'s luminus_names::names::Names = self.names;
        let program: &'s luminus_names::names::Program = self.program;
        let own = |address: usize| address == 0 || names.holds(address);
        match luminus_names::outside::instance(names, program, slot) {
            luminus_names::outside::Instance::Declared(block, member) => {
                InTable::Declared(Some(block), member)
            }
            // A failed instance of the block in work comes before one of
            // the file or of another module.
            _ if (own(slot.0.0) || own(slot.1.0)) && !self.instances_failed.is_empty() => {
                InTable::RestsOn(self.instances_failed[0].0, None)
            }
            luminus_names::outside::Instance::RestsOn(name, failure) => {
                InTable::RestsOn(name, Some(failure))
            }
            luminus_names::outside::Instance::Absent => InTable::Absent,
        }
    }
}

impl<'s> crate::checker::CheckerState<'s> {
    /// The instance at a slot, as whoever reads the table outside this
    /// module takes it: the member, of a block admitted or of the block in
    /// work, or none where the table holds none. An instance whose
    /// declaration failed may be the one, so what asked rests on it, and
    /// that is its error (`resolve::untyped`): no reader takes a failed
    /// instance for none, since `instance` is this module's.
    pub fn instance_told(
        &mut self,
        slot: Slot,
    ) -> Result<Option<Instanced<'s>>, crate::checker::Stop> {
        match self.instance(slot) {
            InTable::Declared(block, member) => Ok(Some((block, member))),
            InTable::Absent => Ok(None),
            InTable::RestsOn(name, failure) => Err(untyped(self, name, failure)),
        }
    }
}
