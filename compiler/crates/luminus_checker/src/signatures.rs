//! The binders of a function type as the source writes them, and the
//! holes in the place of their arguments.
//!
//! The binders of a function type are those the source writes and, before
//! each, one with no name for every `_` in the place of an argument of
//! its type. A function with no `->` gives the tuple of no field.
//!
//! Time: O(the binders and the nodes of their types).

use luminus_diagnostics::{Code, Message};

use luminus_rules::terms::{Class, Kind, Kinded, Unknown};
use luminus_rules::{
    AwaitedSignature, BinderPart, BindersStep, Closing, DefaultPart, Environment, Expected, Fresh,
    Typed, Value,
};
use luminus_syntax::{BinderForm, Expression, Node, Postfix};

use crate::constructors::marked_type;
use crate::elaboration::{Elab, Elaborator, Stop, node as at_node, token as at_token};
use crate::expression::{check_against, not_built, stand_at, text, unknown_type, written_type};

/// A binder of a list of the source, as its rule sees it.
#[derive(Clone, Copy)]
pub(crate) enum Item {
    /// A binder the list writes.
    Binder(Node),
    /// A `_` in the place of an argument in the type of the binder that
    /// follows: a binder with no name, found at each call
    /// (`language/syntax.md`, `_` in a signature).
    Hole(Node),
    /// A local of the scope a member a block binds closes over, by its
    /// place among `Elaboration::closed`, with the node of the member
    /// (`local.rs`).
    Closed(u32, Node),
}

impl Item {
    pub(crate) fn node(self) -> Node {
        match self {
            Self::Binder(node) | Self::Hole(node) | Self::Closed(_, node) => node,
        }
    }
}

/// The binders of a list as they are written, with none added.
pub(crate) fn as_written(binders: &[Node]) -> Vec<Item> {
    binders.iter().copied().map(Item::Binder).collect()
}

/// The binders of a signature: each `_` in the place of an argument in
/// the type of a binder is a binder of its own before it. O(the nodes of
/// the types down to their arguments).
pub(crate) fn of_signature(check: &Elaborator<'_>, binders: &[Node]) -> Vec<Item> {
    let statement = check.elaboration.statement;
    let mut items = Vec::with_capacity(binders.len());
    let mut holes = Vec::new();
    for &binder in binders {
        match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                argument_holes(statement, declared_type, &mut holes);
                items.extend(holes.drain(..).map(Item::Hole));
            }
            // `...` is no binder: the declaration states where it stands
            // (`variadic_place`).
            BinderForm::Variadic => continue,
            _ => {}
        }
        items.push(Item::Binder(binder));
    }
    items
}

/// The node of a binder of the function type written at `node`, by its
/// number among the binders of the type: a binder or a `_`.
pub(crate) fn signature_binder(check: &Elaborator<'_>, node: Node, position: u32) -> Option<Node> {
    let statement = check.elaboration.statement;
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    let binders: Vec<Node> = binders.collect();
    match of_signature(check, &binders).get(position as usize)? {
        Item::Binder(node) | Item::Hole(node) => Some(*node),
        Item::Closed(..) => None,
    }
}

/// How many binders of the function type written at `node` stand before
/// its `...`, where it writes one: those its signature has, `_` in the
/// place of an argument included.
pub(crate) fn variadic_place(check: &Elaborator<'_>, node: Node) -> Option<u32> {
    let statement = check.elaboration.statement;
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    let binders: Vec<Node> = binders.collect();
    let at = binders
        .iter()
        .position(|&binder| matches!(statement.binder(binder), BinderForm::Variadic))?;
    Some(of_signature(check, &binders[..at]).len() as u32)
}

/// The `_` that stand in the place of an argument in a type: an entry of
/// a call, at any depth of calls, in the order they are written. A walk
/// with a stack of its own, so calls nested in their arguments nest
/// nothing.
pub(crate) fn argument_holes(
    statement: luminus_syntax::Statement<'_>,
    node: Node,
    holes: &mut Vec<Node>,
) {
    // Each node with whether it is an entry of a call.
    let mut pending = vec![(node, false)];
    while let Some((node, entry)) = pending.pop() {
        match statement.expression(node) {
            Expression::Hole if entry => holes.push(node),
            Expression::Marked { operand, .. } => pending.push((operand, false)),
            Expression::Operand { primary, postfixes } => {
                // What is pushed last is read first.
                let first = pending.len();
                pending.push((primary, false));
                for postfix in postfixes {
                    let (Postfix::Call(entries) | Postfix::UnnamedConstructor(entries)) =
                        statement.postfix(postfix)
                    else {
                        continue;
                    };
                    let values = entries
                        .into_iter()
                        .map(|entry| statement.entry(entry).value);
                    pending.extend(values.map(|value| (value, true)));
                }
                pending[first..].reverse();
            }
            _ => {}
        }
    }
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
    pub(crate) fn new(check: &mut Elaborator<'_>, binders: &'a [Item]) -> Self {
        Self {
            binders,
            parameters: check.elaboration.of_statement.result_parameters.take(),
        }
    }

    /// The name of a binder, as the block holds it.
    pub(crate) fn name(
        &self,
        check: &mut Elaborator<'_>,
        position: usize,
    ) -> Option<luminus_rules::terms::Name> {
        let written = self.written_name(check, position)?;
        Some(check.check.name(written))
    }

    /// The name a binder writes, where it writes one.
    fn written_name<'s>(&self, check: &Elaborator<'s>, position: usize) -> Option<&'s str> {
        let statement = check.elaboration.statement;
        match self.binders[position] {
            Item::Hole(_) => None,
            Item::Closed(index, _) => Some(check.elaboration.closed[index as usize].name),
            Item::Binder(binder) => match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.token_text(name))
                }
                _ => None,
            },
        }
    }

    /// The type of a binder: the one it writes, or, for a bare name of a
    /// result, the type and the mark of the parameter of that name.
    pub(crate) fn binder(&self, check: &mut Elaborator<'_>, position: usize) -> Elab<BinderPart> {
        let statement = check.elaboration.statement;
        let name = self.name(check, position);
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                // Its type is what the walk of the binder after it asks of
                // the `_`; it stands for an argument of class `ghost`, so
                // it is erased whatever the class of its type
                // (`language/syntax.md`, `_` in a signature).
                let type_ = unknown_type(check, at_node(hole))?;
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
                let run = &check.elaboration;
                let closed = run.closed[index as usize];
                let naming: Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> = run
                    .closed[..index as usize]
                    .iter()
                    .filter_map(|before| before.level.map(|level| (before.local, level)))
                    .collect();
                let type_ = check.written_typed_naming(closed.type_, &naming)?;
                let (mark, constant) = closed.binder();
                return Ok(BinderPart {
                    name: None,
                    mark,
                    constant,
                    type_,
                });
            }
        };
        match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                let (mark, constant, type_node) = marked_type(check, declared_type);
                // A fact the type leaves out is found among the binders
                // before this one, while they are in scope.
                let since = crate::unify::Since::begin(check);
                let type_ = written_type(check, type_node)?;
                crate::stages::settle_hypotheses(check, since)?;
                // What the rule says of the mark is said at the type as
                // written.
                stand_at(check, at_node(declared_type));
                Ok(BinderPart {
                    name,
                    mark,
                    constant,
                    type_,
                })
            }
            BinderForm::Given { name: given, .. } => {
                let run = &check.elaboration;
                let written = statement.token_text(given);
                let parameter = run
                    .find_depth(written)
                    .filter(|depth| self.parameters.is_some_and(|from| *depth >= from))
                    .map(|depth| &run.scope[depth]);
                let Some((Value::Local(local), mark)) =
                    parameter.map(|entry| (entry.local, run.binders[entry.binder as usize].mark))
                else {
                    return Err(check.elaboration.error_found_by(
                        Code::TupleValueWhereTypeIsExpected,
                        "syntax.md#functions",
                        at_token(given),
                        Message::new("`{name}` names no parameter: a field is `name: type`")
                            .with("name", text(written)),
                    ));
                };
                let type_value = check.local_type(local);
                let type_ = check.written_typed(type_value)?;
                stand_at(check, at_token(given));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            _ => Err(not_built(
                check,
                binder,
                "this binder",
                "syntax.md#functions",
            )),
        }
    }

    /// What a binder writes for a call that leaves it out: nothing, `= _`,
    /// or a default, which has the type of the binder.
    pub(crate) fn default(
        &self,
        check: &mut Elaborator<'_>,
        position: usize,
        asked: Expected,
    ) -> Elab<DefaultPart> {
        let statement = check.elaboration.statement;
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                stand_at(check, at_node(hole));
                return Ok(DefaultPart::Found);
            }
            Item::Closed(..) => return Ok(DefaultPart::Written),
        };
        let (BinderForm::Binder { default, .. } | BinderForm::Given { default, .. }) =
            statement.binder(binder)
        else {
            return Err(luminus_rules::Wrong::Malformed.into());
        };
        let default = match default {
            None => DefaultPart::Written,
            Some(node) if matches!(statement.expression(node), Expression::Hole) => {
                DefaultPart::Found
            }
            Some(node) => DefaultPart::Given(check_against(check, node, asked)?),
        };
        // What the rule says of the default is said at the binder.
        stand_at(check, at_node(binder));
        Ok(default)
    }

    /// Brings the variable of a binder into scope, with the mark it
    /// writes.
    pub(crate) fn bound(&self, check: &mut Elaborator<'_>, position: usize, local: Value) {
        self.bound_for(check, position, local, None);
    }

    /// Brings the variable of a binder into scope, with the mark it
    /// writes, standing for `origin` where one is given: a binder of a
    /// loop's invariant stands for what the entry found
    /// (`Elaboration::enter_standing_for`).
    pub(crate) fn bound_for(
        &self,
        check: &mut Elaborator<'_>,
        position: usize,
        local: Value,
        origin: Option<luminus_rules::Local>,
    ) {
        let written = self.written_name(check, position);
        let mark = self.mark(check, position);
        let run = &mut check.elaboration;
        // A local a member closes over is found at its level from here.
        if let Item::Closed(index, _) = self.binders[position] {
            run.closed[index as usize].level = Some(crate::elaboration::next_level(&run.scope));
        }
        if let (Item::Hole(hole), Value::Local(local)) = (self.binders[position], local) {
            run.of_statement
                .signature_holes
                .push((hole, run.scope.len() as u32, local));
        }
        match origin {
            Some(origin) => run.enter_standing_for(written, local, mark, origin),
            None => run.enter_marked(written, local, mark),
        }
    }

    /// The mark a binder writes: of its type, of the parameter it names,
    /// `ghost` for a `_`, and of the local a member closes over.
    pub(crate) fn mark(&self, check: &mut Elaborator<'_>, position: usize) -> Option<Class> {
        match self.binders[position] {
            Item::Binder(binder) => match check.elaboration.statement.binder(binder) {
                BinderForm::Binder { declared_type, .. } => marked_type(check, declared_type).0,
                BinderForm::Given { name, .. } => {
                    let run = &check.elaboration;
                    let text = run.statement.token_text(name);
                    run.find(text)
                        .and_then(|entry| run.binders[entry.binder as usize].mark)
                }
                _ => None,
            },
            Item::Hole(_) => Some(Class::Ghost),
            Item::Closed(index, _) => check.elaboration.closed[index as usize].binder().0,
        }
    }
}

/// The rule of a function type, driven (`luminus_rules`, `binders.rs`):
/// `binder` walks the type of each binder in the environment of those
/// before it, `default` its default at the type of the binder, `bound` is
/// told each binder bound before the next part is walked, and `result`
/// walks the result under them all. The answer is the type typed, and
/// its kind. `signature` is given where it is the declared type of the
/// member in work (`luminus_rules`, `AwaitedSignature`). The binders
/// `bound` enters are in scope for the walk and left when the rule ends,
/// on every path: the scope is a bracket the caller cannot leave open.
#[expect(clippy::too_many_arguments, reason = "the parts of a function type")]
pub(crate) fn function_type_driven<'s>(
    check: &mut Elaborator<'s>,
    count: usize,
    stated: Option<Kind>,
    (builds, signature): (Option<usize>, Option<AwaitedSignature>),
    mut binder: impl FnMut(&mut Elaborator<'s>, usize, Environment) -> Elab<BinderPart>,
    mut default: impl FnMut(&mut Elaborator<'s>, usize, Environment, Expected) -> Elab<DefaultPart>,
    mut bound: impl FnMut(&mut Elaborator<'s>, usize, Value),
    result: impl FnOnce(&mut Elaborator<'s>, Environment) -> Elab<Typed>,
) -> Elab<(Typed, Kinded<Unknown>)> {
    let depth = check.elaboration.scope.len();
    let typed = (|| -> Elab<(Typed, Kinded<Unknown>)> {
        let step = check.function_type(Fresh::NEW, count, stated, builds, signature)?;
        let asking = binders_driven(check, step, &mut binder, &mut default, &mut bound)?;
        if let Some((position, local)) = asking.bound() {
            bound(check, position, local);
        }
        let walked = result(check, asking.inside())?;
        let (typed, kind, _) = asking.answer(check, walked)?;
        Ok((typed, kind))
    })();
    check.elaboration.leave(depth);
    typed
}

/// The rule of a tuple type, driven as `function_type_driven` drives the
/// binders of a function type, and the scope left as it was found.
pub(crate) fn tuple_type_driven<'s>(
    check: &mut Elaborator<'s>,
    count: usize,
    mut binder: impl FnMut(&mut Elaborator<'s>, usize, Environment) -> Elab<BinderPart>,
    mut default: impl FnMut(&mut Elaborator<'s>, usize, Environment, Expected) -> Elab<DefaultPart>,
    mut bound: impl FnMut(&mut Elaborator<'s>, usize, Value),
) -> Elab<Typed> {
    let depth = check.elaboration.scope.len();
    let typed = check
        .tuple_type(Fresh::NEW, count)
        .map_err(Stop::from)
        .and_then(|step| binders_driven(check, step, &mut binder, &mut default, &mut bound));
    check.elaboration.leave(depth);
    typed
}

/// The steps of a telescope of binders, each answered until every binder
/// is bound: the step after the last.
fn binders_driven<'s, E: Closing>(
    check: &mut Elaborator<'s>,
    mut step: BindersStep<E>,
    binder: &mut impl FnMut(&mut Elaborator<'s>, usize, Environment) -> Elab<BinderPart>,
    default: &mut impl FnMut(&mut Elaborator<'s>, usize, Environment, Expected) -> Elab<DefaultPart>,
    bound: &mut impl FnMut(&mut Elaborator<'s>, usize, Value),
) -> Elab<E::Closed> {
    loop {
        step = match step {
            BindersStep::Binder(asking) => {
                if let Some((position, local)) = asking.bound() {
                    bound(check, position, local);
                }
                let position = asking.position();
                let part = binder(check, position, asking.inside())?;
                let asking = asking.answer(check, part)?;
                let written = default(check, position, asking.inside(), asking.expected())?;
                asking.answer(check, written)?
            }
            BindersStep::Waits(waiting) => crate::unify::went_on(check, *waiting)?,
            BindersStep::Closed(closed) => return Ok(closed),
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
    check: &mut Elaborator<'s>,
    stated: Option<Kind>,
    builds: (Option<usize>, Option<AwaitedSignature>),
    binders: &[Item],
    result: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
) -> Elab<(Typed, Kinded<Unknown>)> {
    let run = &mut check.elaboration;
    let depth = run.scope.len();
    let holes = run.of_statement.signature_holes.len();
    let source = SourceBinders::new(check, binders);
    let typed = crate::signatures::function_type_driven(
        check,
        binders.len(),
        stated,
        builds,
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
        |check, _| {
            check.elaboration.of_statement.result_parameters = Some(depth);
            // A fact the result leaves out is found among the binders,
            // while they are in scope.
            let since = crate::unify::Since::begin(check);
            let result = result(check);
            check.elaboration.of_statement.result_parameters = None;
            let result = result?;
            crate::stages::settle_hypotheses(check, since)?;
            Ok::<_, Stop>(result)
        },
    );
    check
        .elaboration
        .of_statement
        .signature_holes
        .truncate(holes);
    typed
}
