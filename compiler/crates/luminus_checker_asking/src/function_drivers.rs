//! The drivers of a telescope of binders, of a function type and of a
//! tuple type (`binders_driven`, `function_type_driven`,
//! `tuple_type_driven`), and of a function (`function_driven`, `driven`),
//! each of which leaves the scope as it found it on every path; and the
//! one reading of the binders of a signature (`of_signature`,
//! `signature_binder`, `argument_holes`).
//!
//! Time: O(the binders) beside the walk of their types.

use crate::layer::Asking;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_reduced::{BinderForm, Expression, Node, Postfix};
use luminus_rules::terms::{Kind, Kinded, Unknown};
use luminus_rules::{
    AwaitedBody, AwaitedSignature, BinderPart, BindersStep, Closing, DefaultPart, Environment,
    Expected, Fresh, FunctionStep, Typed, Value,
};

/// The binders of a signature: each `_` in the place of an argument in
/// the type of a binder is a binder of its own before it. O(the nodes of
/// the types down to their arguments).
pub fn of_signature(check: &Asking<'_>, binders: &[Node]) -> Vec<Item> {
    let statement = check.state.statement();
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
            BinderForm::Given { .. } | BinderForm::Error => {}
        }
        items.push(Item::Binder(binder));
    }
    items
}

/// The node of a binder of the function type written at `node`, by its
/// number among the binders of the type: a binder or a `_`.
pub(crate) fn signature_binder(check: &Asking<'_>, node: Node, position: u32) -> Option<Node> {
    let statement = check.state.statement();
    let (Expression::Function { binders, .. } | Expression::FunctionType { binders, .. }) =
        statement.expression(node)
    else {
        return None;
    };
    let binders: Vec<Node> = binders.collect();
    match of_signature(check, &binders).get(position as usize)? {
        Item::Binder(node) | Item::Hole(node) => Some(*node),
        Item::Closed(..) | Item::Stated(..) => None,
    }
}

/// The `_` that stand in the place of an argument in a type: an entry of
/// a call, at any depth of calls, in the order they are written. A walk
/// with a stack of its own, so calls nested in their arguments nest
/// nothing.
pub fn argument_holes(
    statement: luminus_reduced::Statement<'_>,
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
                    let Postfix::Call(entries) = statement.postfix(postfix) else {
                        continue;
                    };
                    let values = entries
                        .into_iter()
                        .map(|entry| statement.entry(entry).value);
                    pending.extend(values.map(|value| (value, true)));
                }
                pending[first..].reverse();
            }
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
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
            | Expression::Error => {}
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
pub fn function_type_driven<'s, L: crate::layer::ReachesAsking<'s>>(
    check: &mut L,
    count: usize,
    stated: Option<Kind>,
    (builds, signature): (Option<usize>, Option<AwaitedSignature>),
    mut binder: impl FnMut(&mut L, usize, Environment) -> Stopping<BinderPart>,
    mut default: impl FnMut(&mut L, usize, Environment, Expected) -> Stopping<DefaultPart>,
    mut bound: impl FnMut(&mut L, usize, Value),
    result: impl FnOnce(&mut L, Environment) -> Stopping<Typed>,
) -> Stopping<(Typed, Kinded<Unknown>)> {
    let depth = check.asking().state.scope().len();
    let typed = (|| -> Stopping<(Typed, Kinded<Unknown>)> {
        let step = check
            .checker()
            .function_type(Fresh::NEW, count, stated, builds, signature)?;
        let asking = binders_driven(check, step, &mut binder, &mut default, &mut bound)?;
        if let Some((position, local)) = asking.bound() {
            bound(check, position, local);
        }
        let walked = result(check, asking.inside())?;
        let (typed, kind, _) = asking.answer(check.asking(), walked)?;
        Ok((typed, kind))
    })();
    check.asking().state.leave(depth);
    typed
}

/// The rule of a tuple type, driven as `function_type_driven` drives the
/// binders of a function type, and the scope left as it was found.
pub fn tuple_type_driven<'s, L: crate::layer::ReachesAsking<'s>>(
    check: &mut L,
    count: usize,
    mut binder: impl FnMut(&mut L, usize, Environment) -> Stopping<BinderPart>,
    mut default: impl FnMut(&mut L, usize, Environment, Expected) -> Stopping<DefaultPart>,
    mut bound: impl FnMut(&mut L, usize, Value),
) -> Stopping<Typed> {
    let depth = check.asking().state.scope().len();
    let typed = check
        .checker()
        .tuple_type(Fresh::NEW, count)
        .map_err(Stop::from)
        .and_then(|step| binders_driven(check, step, &mut binder, &mut default, &mut bound));
    check.asking().state.leave(depth);
    typed
}

/// The steps of a telescope of binders, each answered until every binder
/// is bound: the step after the last.
pub(crate) fn binders_driven<'s, L: crate::layer::ReachesAsking<'s>, E: Closing>(
    check: &mut L,
    mut step: BindersStep<E>,
    binder: &mut impl FnMut(&mut L, usize, Environment) -> Stopping<BinderPart>,
    default: &mut impl FnMut(&mut L, usize, Environment, Expected) -> Stopping<DefaultPart>,
    bound: &mut impl FnMut(&mut L, usize, Value),
) -> Stopping<E::Closed> {
    loop {
        step = match step {
            BindersStep::Binder(asking) => {
                if let Some((position, local)) = asking.bound() {
                    bound(check, position, local);
                }
                let position = asking.position();
                let part = binder(check, position, asking.inside())?;
                let asking = asking.answer(check.asking(), part)?;
                let written = default(check, position, asking.inside(), asking.expected())?;
                asking.answer(check.asking(), written)?
            }
            BindersStep::Waits(waiting) => crate::unify::went_on(check.asking(), *waiting)?,
            BindersStep::Closed(closed) => return Ok(closed),
        }
    }
}

/// The rule of a function, driven (`luminus_rules`, `binders.rs`): each
/// binder states none and takes the type's, named as `name` says at its
/// position; `entered` is told each binder entered before the next part
/// is walked, and `body` walks the body under every binder at the result
/// type.
pub fn driven<'s, L: crate::layer::ReachesAsking<'s>>(
    check: &mut L,
    mut step: FunctionStep,
    mut name: impl FnMut(&mut L, usize) -> Option<luminus_rules::terms::Name>,
    mut entered: impl FnMut(&mut L, usize, Value, Option<luminus_rules::terms::Class>),
    body: impl FnOnce(&mut L, Environment, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let mut body = Some(body);
    loop {
        step = match step {
            FunctionStep::Binder(asking) => {
                for &(position, local, mark) in asking.entered() {
                    entered(check, position, local, mark);
                }
                let named = name(check, asking.position());
                asking.answer_stated(check.asking(), named)?
            }
            FunctionStep::Body(asking) => {
                for &(position, local, mark) in asking.entered() {
                    entered(check, position, local, mark);
                }
                let body = body.take().ok_or(luminus_rules::Wrong::malformed())?;
                let walked = body(check, asking.inside(), asking.expected())?;
                asking.answer(check.asking(), walked)?
            }
            FunctionStep::Waits(waiting) => crate::unify::went_on(check.asking(), *waiting)?,
            FunctionStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// The rule of a function against the type expected, of the kind
/// `stated` where it states one and of `count` binders, driven
/// (`driven`); `awaited` is given where it is the body a member or a join
/// point in work awaits (`luminus_rules`, `AwaitedBody`). The binders
/// `entered` enters are left when the rule ends, on every path: the scope
/// is a bracket the caller cannot leave open.
pub fn function_driven<'s, L: crate::layer::ReachesAsking<'s>>(
    check: &mut L,
    (expected, awaited): (Expected, Option<AwaitedBody>),
    stated: Option<Kind>,
    count: usize,
    name: impl FnMut(&mut L, usize) -> Option<luminus_rules::terms::Name>,
    entered: impl FnMut(&mut L, usize, Value, Option<luminus_rules::terms::Class>),
    body: impl FnOnce(&mut L, Environment, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let depth = check.asking().state.scope().len();
    let typed = check
        .checker()
        .function(Fresh::NEW, expected, (stated, count), awaited)
        .map_err(Stop::from)
        .and_then(|step| driven(check, step, name, entered, body));
    check.asking().state.leave(depth);
    typed
}

/// A binder of a list of the source, as its rule sees it.
#[derive(Clone, Copy)]
pub enum Item {
    /// A binder the list writes.
    Binder(Node),
    /// A `_` in the place of an argument in the type of the binder that
    /// follows: a binder with no name, found at each call
    /// (`language/syntax.md`, `_` in a signature).
    Hole(Node),
    /// A local of the scope a member a block binds closes over, by its
    /// place among `CheckerState::closed`, with the node of the member
    /// (`luminus_checker`, `local.rs`).
    Closed(u32, Node),
    /// A binder with no name the walk states, of the type it gives, found
    /// at each call: what a thread owes, `Obligations(thread, .Nil)`,
    /// which an `unbounded` loop carries where code runs
    /// (`language/syntax.md`, May not end), of the type of the token the
    /// search found at the entry, with the `loop`; and what the body of
    /// `main` is entered under (`language/library.md`, `main`), with the
    /// function.
    Stated(Node, Value),
}

impl Item {
    pub fn node(self) -> Node {
        match self {
            Self::Binder(node)
            | Self::Hole(node)
            | Self::Closed(_, node)
            | Self::Stated(node, _) => node,
        }
    }
}
