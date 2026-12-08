//! The binders of a function type as the source writes them, and the
//! holes in the place of their arguments.
//!
//! The binders of a function type are those the source writes and, before
//! each, one with no name for every `_` in the place of an argument of
//! its type. A function with no `->` gives the tuple of no field.
//!
//! Time: O(the binders and the nodes of their types).

use crate::construction::constructors::marked_type;
use crate::walk::entries::{check_against, not_built, written_type};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{BinderForm, Node};
use luminus_checker_asking::function_drivers::{Item, of_signature};
use luminus_checker_report::blame::text;
use luminus_checker_state::checker::{Stopping, name as at_name, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::{stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::waits::stages::settled_in_scope;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Class, Kinded, Unknown};
use luminus_rules::{AwaitedSignature, BinderPart, DefaultPart, Expected, Typed};

/// The binders of a list as they are written, with none added.
pub(crate) fn as_written(binders: &[Node]) -> Vec<Item> {
    binders.iter().copied().map(Item::Binder).collect()
}

/// How many binders of the function type written at `node` stand before
/// its `...`, where it writes one: those its signature has, `_` in the
/// place of an argument included.
pub(crate) fn variadic_place(check: &Walking<'_>, node: Node) -> Option<u32> {
    let statement = check.checker.here.statement();
    let (binders, _) = statement.expression(node).function()?.signature()?;
    let binders: Vec<Node> = binders.collect();
    let at = binders
        .iter()
        .position(|&binder| statement.binder(binder).is_variadic())?;
    Some(of_signature(&check.checker, &binders[..at]).len() as u32)
}

/// The binders of the source of a function type or of a tuple type, as
/// the three parts their rule asks of its driver.
pub(crate) struct SourceBinders<'a> {
    binders: &'a [Item],
    /// Where the binders of the function whose result these are start in
    /// the scope: a bare name then names one of them.
    parameters: Option<usize>,
}

impl<'a> SourceBinders<'a> {
    pub(crate) fn new(check: &mut Walking<'_>, binders: &'a [Item]) -> Self {
        Self {
            binders,
            parameters: check.statement_walk.take_result_parameters(),
        }
    }

    /// The name of a binder, as the block holds it.
    pub(crate) fn name(
        &self,
        check: &mut Walking<'_>,
        position: usize,
    ) -> Option<luminus_rules::terms::Name> {
        let written = self.written_name(check, position)?;
        Some(check.checker.rules.name(written))
    }

    /// The name a binder writes, where it writes one.
    fn written_name<'s>(&self, check: &Walking<'s>, position: usize) -> Option<&'s str> {
        let statement = check.checker.here.statement();
        match self.binders[position] {
            Item::Hole(_) | Item::Stated(..) => None,
            Item::Closed(index, _) => Some(check.local_members.closed(index).name),
            Item::Binder(binder) => statement
                .binder(binder)
                .name()
                .map(|name| statement.text(name)),
        }
    }

    /// The type of a binder: the one it writes, or, for a bare name of a
    /// result, the type and the mark of the parameter of that name.
    pub(crate) fn binder(&self, check: &mut Walking<'_>, position: usize) -> Stopping<BinderPart> {
        let statement = check.checker.here.statement();
        let name = self.name(check, position);
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                // Its type is what the walk of the binder after it asks of
                // the `_`; it stands for an argument of class `ghost`, so
                // it is erased whatever the class of its type
                // (`language/syntax.md`, `_` in a signature).
                let type_ = unknown_type(check.checker(), at_node(hole))?;
                return Ok(BinderPart {
                    name,
                    mark: Some(Class::Ghost),
                    constant: false,
                    type_,
                });
            }
            // A local the member closes over: its type written over the
            // binders before it that stand for locals, a key a key and
            // any other erased; a call fills it, so it has no name.
            Item::Closed(index, _) => {
                let closed = check.local_members.closed(index);
                let naming: Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> = check
                    .local_members
                    .closed_before(index)
                    .iter()
                    .filter_map(|before| before.level.map(|level| (before.local, level)))
                    .collect();
                let type_ = check
                    .checker
                    .rules
                    .writing()
                    .written_typed_naming(closed.type_, &naming)?;
                let (mark, constant) = closed.binder();
                return Ok(BinderPart {
                    name: None,
                    mark,
                    constant,
                    type_,
                });
            }
            // What the thread owes, at the type of the token found.
            Item::Stated(_, type_) => {
                return Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_: check.checker.rules.writing().written_typed(type_)?,
                });
            }
        };
        match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                let (mark, constant, type_node) = marked_type(check, declared_type);
                // A fact the type leaves out is found among the binders
                // before this one, while they are in scope.
                let type_ = settled_in_scope(check, |check| written_type(check, type_node))?;
                // What the rule says of the mark is said at the type as
                // written.
                stand_at(check.tokens().checker, at_node(declared_type));
                Ok(BinderPart {
                    name,
                    mark,
                    constant,
                    type_,
                })
            }
            BinderForm::Given { name: given, .. } => {
                let written = statement.text(given);
                let parameter = check
                    .checker
                    .scope
                    .find_depth(written)
                    .filter(|depth| self.parameters.is_some_and(|from| *depth >= from))
                    .map(|depth| &check.checker.scope.entries()[depth]);
                let Some((Some(local), mark)) = parameter.map(|entry| {
                    (
                        Some(entry.local),
                        check.checker.scope.binders()[entry.binder as usize].mark,
                    )
                }) else {
                    return Err(check.checker.error_found_by(
                        Code::TupleValueWhereTypeIsExpected,
                        "syntax.md#functions",
                        at_name(given),
                        Message::new("`{name}` names no parameter: a field is `name: type`")
                            .with("name", text(written)),
                    ));
                };
                let type_value = check.checker.rules.local_type(local);
                let type_ = check.checker.rules.writing().written_typed(type_value)?;
                stand_at(check.tokens().checker, at_name(given));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            BinderForm::Variadic | BinderForm::Error => Err(not_built(
                &mut check.checker,
                binder,
                "this binder",
                "syntax.md#functions",
            )
            .into()),
        }
    }

    /// What a binder writes for a call that leaves it out: nothing, `= _`,
    /// or a default, which has the type of the binder.
    // tidy(decides is_hole): a default `= _` is found
    pub(crate) fn default(
        &self,
        check: &mut Walking<'_>,
        position: usize,
        asked: Expected,
    ) -> Stopping<DefaultPart> {
        let statement = check.checker.here.statement();
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) | Item::Stated(hole, _) => {
                stand_at(check.tokens().checker, at_node(hole));
                return Ok(DefaultPart::Found);
            }
            Item::Closed(..) => return Ok(DefaultPart::Written),
        };
        let default = match statement.binder(binder) {
            BinderForm::Binder { default, .. } | BinderForm::Given { default, .. } => default,
            BinderForm::Variadic | BinderForm::Error => {
                return Err(luminus_rules::Wrong::malformed().into());
            }
        };
        let default = match default {
            None => DefaultPart::Written,
            Some(node) if statement.expression(node).is_hole() => DefaultPart::Found,
            Some(node) => DefaultPart::Given(check_against(check, node, asked)?),
        };
        // What the rule says of the default is said at the binder.
        stand_at(check.tokens().checker, at_node(binder));
        Ok(default)
    }

    /// Brings the variable of a binder into scope, with the mark it
    /// writes.
    pub(crate) fn bound(
        &self,
        check: &mut Walking<'_>,
        position: usize,
        local: luminus_rules::Local,
    ) {
        self.bound_for(check, position, local, None);
    }

    /// Brings the variable of a binder into scope, with the mark it
    /// writes, standing for `origin` where one is given: a binder of a
    /// loop's invariant stands for what the entry found
    /// (`Scope::enter_standing_for`).
    pub(crate) fn bound_for(
        &self,
        check: &mut Walking<'_>,
        position: usize,
        local: luminus_rules::Local,
        origin: Option<luminus_rules::Local>,
    ) {
        let written = self.written_name(check, position);
        let mark = self.mark(check, position);
        // A local a member closes over is found at its level from here.
        if let Item::Closed(index, _) = self.binders[position] {
            let level = luminus_checker_state::checker::next_level(check.checker.scope.entries());
            check.local_members.closed_at(index as usize, level);
        }
        if let Item::Hole(hole) = self.binders[position] {
            check.statement_walk.signature_hole((
                hole,
                check.checker.scope.entries().len() as u32,
                local,
            ));
        }
        match origin {
            Some(origin) => check
                .checker
                .scope
                .enter_standing_for(written, local, mark, origin),
            None => check.checker.scope.enter_marked(written, local, mark),
        }
    }

    /// The mark a binder writes: of its type, of the parameter it names,
    /// `ghost` for a `_`, and of the local a member closes over.
    pub(crate) fn mark(&self, check: &mut Walking<'_>, position: usize) -> Option<Class> {
        match self.binders[position] {
            Item::Binder(binder) => {
                match check.checker.here.statement().binder(binder) {
                    BinderForm::Binder { declared_type, .. } => marked_type(check, declared_type).0,
                    BinderForm::Given { name, .. } => {
                        let text = check.checker.here.statement().text(name);
                        check.checker.scope.find(text).and_then(|entry| {
                            check.checker.scope.binders()[entry.binder as usize].mark
                        })
                    }
                    BinderForm::Variadic | BinderForm::Error => None,
                }
            }
            Item::Hole(_) => Some(Class::Ghost),
            Item::Stated(..) => None,
            Item::Closed(index, _) => check.local_members.closed(index).binder().0,
        }
    }
}

/// The rule of a function type over the binders of the source, with what
/// gives the result: the type typed, and its kind, the one `stated` or
/// the one the rule finds. `builds` says the binders are those of a
/// constructor, with how many of them are the binders of its former,
/// beside the signature its rule is given where the type is the declared
/// type of the member in work. The scope is left as it was found.
pub(crate) fn binders_to<'s>(
    check: &mut Walking<'s>,
    stated: Option<luminus_rules::KindStated>,
    builds: (Option<usize>, Option<AwaitedSignature>),
    binders: &[Item],
    result: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<(Typed, Kinded<Unknown>)> {
    let depth = check.checker.scope.entries().len();
    let holes = check.statement_walk.signature_holes().len();
    let source = SourceBinders::new(check, binders);
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        binders.len(),
        stated,
        builds,
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
        |check, _| {
            // A fact the result leaves out is found among the binders,
            // while they are in scope.
            let parameters = crate::walk::statement::ResultParameters(Some(depth));
            settled_in_scope(check, |check| {
                luminus_structures::setting::with(check, parameters, result)
            })
        },
    );
    check.statement_walk.drop_signature_holes(holes);
    typed
}
