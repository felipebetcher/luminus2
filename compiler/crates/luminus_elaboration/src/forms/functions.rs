//! A function, read as its value or as its signature, and a block
//! (`language/syntax.md`, Functions and Blocks).
//!
//! - **A function's signature** is a function type over its binders, a
//!   type hole for each, to its result, a hole under all of them. A
//!   function with no body is that function type as a value too.
//! - **A function as a value** is a function over the same binders, its
//!   body a hole under them. It is checked against its signature, which
//!   gives its result, so it writes none.
//! - **The kind** is the mark's, `ghost` erased and `tracked` tracked;
//!   where none is written it is a hole, which the checker's rule finds:
//!   from the result for a function type, from the type expected for a
//!   function.
//! - **A block** is a sequence: a binding for each statement, under the
//!   names before it, then its value under all of them. A binding with a
//!   written type is of a hole for that type; one with none, and a
//!   statement whose value is discarded, are of a type hole its value
//!   decides: the value is read with no type expected
//!   (`Reading::Inferred`), and the type hole is of a sort written at the
//!   statement's own place.
//!
//! A function inside a body binds `self` to itself, so it is no value of
//! a sequence's binding: it is counted apart, with a function that writes
//! no result, which gives `Unit`, and a block with no value.
//!
//! Time: O(the binders, or the statements), a hole for each part.

use luminus_checker::{Scope, Wrong, value_at};
use luminus_rules::{Array, Feature, Refusal, Rules, Within, indices, waits};
use luminus_syntax::{Expression, Mark, Node, Pattern, StatementForm};
use luminus_terms::{Bound, Class, Kind, Kinded, Name, SourcePlace, Term};

use crate::Elaborating;
use crate::forms::{At, binder_marked, binders, kind_hole, node_kinds, part};
use crate::holes::{Locals, NodeTerm, Reading, TypeOfHole, Written};

pub struct Functions;
impl Feature for Functions {}

node_kinds!(Functions: FunctionSignature, FunctionValue, MarkedSignature, MarkedValue, BlockForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Functions, R>,
) -> Within<'w, Elaborating<'b>, Functions, impl Rules<'w, Elaborating<'b>>> {
    feature
        .answer_for::<FunctionSignature, _, _, _>(function_signature)
        .answer_for::<FunctionValue, _, _, _>(function_value)
        .answer_for::<MarkedSignature, _, _, _>(marked_signature)
        .answer_for::<MarkedValue, _, _, _>(marked_value)
        .answer_for::<BlockForm, _, _, _>(block)
}

/// Where the node a question asks of stands.
fn asked_at<'b>(question: NodeTerm, world: &Elaborating<'b>) -> Result<At<'b>, Refusal> {
    let (hole, _) = world.node_asked(question);
    world
        .at(hole)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))
}

/// The function a mark stands on, and the kind it writes: `ghost` erased,
/// `tracked` tracked.
fn marked_function(at: At<'_>) -> Option<(Node, Kind)> {
    let Expression::Marked {
        mark: Some(mark),
        lowest: false,
        constant: false,
        operand,
    } = at.statement.expression(at.node)
    else {
        return None;
    };
    let Expression::Function { .. } = at.statement.expression(operand) else {
        return None;
    };
    match mark {
        Mark::Ghost => Some((operand, Kind::Erased)),
        Mark::Tracked => Some((operand, Kind::Tracked)),
        Mark::Free | Mark::Linear | Mark::Proposition => None,
    }
}

/// Whether the node of `at` is the whole value of its definition, of the
/// top level: a function there is its member, which `self` names.
fn whole_value(at: At<'_>, world: &Elaborating<'_>) -> bool {
    let StatementForm::Definition { value, .. } = at.statement.statement(at.statement.root())
    else {
        return false;
    };
    value == at.node && world.locals(at.locals).is_empty()
}

#[waits]
pub(crate) fn function_signature<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let at = asked_at(question, world)?;
    signature(at, (at.node, None), world).await
}

#[waits]
pub(crate) fn function_value<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let at = asked_at(question, world)?;
    let whole = whole_value(at, world);
    value(at, (at.node, None, whole), world).await
}

#[waits]
pub(crate) fn marked_signature<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let at = asked_at(question, world)?;
    let Some((function, kind)) = marked_function(at) else {
        return Err(world.node_fault(Wrong::Unwritten("Marked as a signature")));
    };
    signature(at, (function, Some(kind)), world).await
}

#[waits]
pub(crate) fn marked_value<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let at = asked_at(question, world)?;
    let Some((function, kind)) = marked_function(at) else {
        return Err(world.node_fault(Wrong::Unwritten("Marked")));
    };
    let whole = whole_value(at, world);
    value(at, (function, Some(kind), whole), world).await
}

/// The kind a function writes, or a hole the checker's rule decides.
#[waits]
fn kind_of<'w, 'b>(
    marked: Option<Kind>,
    world: &'w Elaborating<'b>,
) -> Result<Kinded<luminus_rules::Cell>, Refusal> {
    match marked {
        Some(kind) => Ok(Kinded::Is(kind)),
        None => Ok(Kinded::Waits(kind_hole(world).await?)),
    }
}

/// The parts of a function as written.
struct Parts {
    binders: Array<Node>,
    result: Option<Node>,
    body: Option<Node>,
}

/// The parts of the function `function` of `at`'s statement.
fn function_of(at: At<'_>, function: Node, world: &Elaborating<'_>) -> Result<Parts, Refusal> {
    let Expression::Function {
        name,
        binders,
        result,
        body,
    } = at.statement.expression(function)
    else {
        return Err(world.node_fault(Wrong::Malformed));
    };
    if name.is_some() {
        return Err(world.node_fault(Wrong::Unwritten("a function with a label")));
    }
    Ok(Parts {
        binders: Array::of(binders, world),
        result,
        body,
    })
}

/// The function type the function `function` of `at`'s statement writes,
/// of the kind `marked`, or a kind hole.
#[waits]
fn signature<'w, 'b>(
    at: At<'b>,
    (function, marked): (Node, Option<Kind>),
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let Parts {
        binders: nodes,
        result,
        ..
    } = function_of(at, function, world)?;
    let Some(result) = result else {
        return Err(world.node_fault(Wrong::Unwritten("a function with no value")));
    };
    let (binders, scope, locals) = binders(at, nodes, (at.scope, at.locals), world).await?;
    let (_, result) = part(
        at,
        (result, Reading::Value),
        (scope, locals, TypeOfHole::None),
        world,
    )
    .await?;
    let kind = kind_of(marked, world).await?;
    let written = world.world.growing();
    Ok(Written(written.function_type(
        kind,
        binders.read(world),
        result,
    )))
}

/// The function `function` of `at`'s statement as a value, of the kind
/// `marked`, or a kind hole; `whole` where it is the whole value of its
/// definition. With no body it is its function type.
#[waits]
fn value<'w, 'b>(
    at: At<'b>,
    (function, marked, whole): (Node, Option<Kind>, bool),
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let Parts {
        binders: nodes,
        result,
        body,
    } = function_of(at, function, world)?;
    let Some(body) = body else {
        return signature(at, (function, marked), world).await;
    };
    if !whole {
        return Err(world.node_fault(Wrong::Unwritten("a function inside a body")));
    }
    if result.is_none() {
        return Err(world.node_fault(Wrong::Unwritten("a function with no value")));
    }
    let (binders, scope, locals) = binders(at, nodes, (at.scope, at.locals), world).await?;
    let (_, body) = part(
        at,
        (body, Reading::Value),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let kind = kind_of(marked, world).await?;
    let written = world.world.growing();
    Ok(Written(written.function(kind, binders.read(world), body)))
}

/// A binding of a sequence as written: its type, mark, whether it is a
/// key, and its value.
type Binding = (Term, Option<Class>, bool, Term);

#[waits]
pub(crate) fn block<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let at = asked_at(question, world)?;
    let Expression::Block { items, has_value } = at.statement.expression(at.node) else {
        return Err(world.node_fault(Wrong::Malformed));
    };
    if !has_value {
        return Err(world.node_fault(Wrong::Unwritten("a block with no value")));
    }
    let items = Array::of(items, world);
    let count = items.len() - 1;
    let mut bindings: Array<Binding> = Array::new();
    let mut names: Array<Option<Name>> = Array::new();
    let (mut scope, mut locals) = (at.scope, at.locals);
    for index in indices(0..count) {
        let item = items.read(world)[index];
        let (binding, name) = statement(at, item, (scope, locals), world).await?;
        let (type_, ..) = binding;
        let checker = &world.world;
        let type_value = value_at(checker.asked_at(scope, type_), type_, checker).await?;
        scope = checker.scope_bound(scope, type_value);
        locals = world.locals_with(locals, &[name]);
        let text = name.map(|name| checker.growing().name(at.statement.token_text(name)));
        bindings = bindings.with(binding, world);
        names = names.with(text, world);
    }
    let last = items.read(world)[count];
    let (_, result) = part(
        at,
        (last, Reading::Value),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    if count == 0 {
        return Ok(Written(result));
    }
    let statements: Vec<Bound> = bindings
        .read(world)
        .iter()
        .map(|&(type_, mark, constant, value)| Bound::Bind {
            type_,
            mark,
            constant,
            value,
        })
        .collect();
    let written = world.world.growing();
    Ok(Written(written.sequence(
        &statements,
        names.read(world),
        result,
    )))
}

/// The binding the statement `item` of a block of `at`'s statement writes,
/// at `scope` with the names `locals`, and the name it binds.
#[waits]
fn statement<'w, 'b>(
    at: At<'b>,
    item: Node,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(Binding, Option<luminus_syntax::Token>), Refusal> {
    let source = at.statement;
    let (name, declared, value) = match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type,
            value,
            attributes: None,
            public: false,
        } => (Some(name), declared_type, value),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Name(name) => (Some(name), None, value),
            Pattern::Hole => (None, None, value),
            _ => return Err(world.node_fault(Wrong::Unwritten("a binding by a pattern"))),
        },
        StatementForm::Binding { .. } => {
            return Err(world.node_fault(Wrong::Unwritten("a binding by a pattern")));
        }
        StatementForm::Expression(value) => (None, None, value),
        StatementForm::Write { .. } => return Err(world.node_fault(Wrong::Unwritten("a write"))),
        _ => return Err(world.node_fault(Wrong::Malformed)),
    };
    let binding = match declared {
        Some(declared) => {
            let (mark, constant, declared) = binder_marked(source, declared);
            let (type_cell, type_) = part(
                at,
                (declared, Reading::Value),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?;
            let (_, value) = part(
                at,
                (value, Reading::Value),
                (scope, locals, TypeOfHole::Given(type_cell)),
                world,
            )
            .await?;
            (type_, mark, constant, value)
        }
        None => {
            let place = SourcePlace {
                statement: at.index,
                node: item.word(),
            };
            let (cell, value) = part(
                at,
                (value, Reading::Inferred),
                (scope, locals, TypeOfHole::Sorted(place)),
                world,
            )
            .await?;
            let type_ = world.type_mention(cell, locals)?;
            (type_, None, false, value)
        }
    };
    Ok((binding, name))
}

impl Elaborating<'_> {
    /// The mention of the type hole of `hole`, a hole with the names
    /// `locals`, where it stands.
    pub(crate) fn type_mention(
        &self,
        hole: luminus_rules::Cell,
        locals: Locals,
    ) -> Result<Term, Refusal> {
        let type_ = self
            .hole(hole)
            .and_then(|entry| entry.type_)
            .ok_or_else(|| self.node_fault(Wrong::Malformed))?;
        let depth = self.locals(locals).len() as u32;
        let renaming: Vec<u32> = (0..depth).rev().collect();
        self.world
            .growing()
            .unknown(depth, type_, &renaming)
            .map_err(|_| self.node_fault(Wrong::Malformed))
    }
}
