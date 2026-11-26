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
//!   where none is written it is a hole. A function type's is found by
//!   the language's rule, from the classes of its result and its binders,
//!   in an action of its own (`FindKind`), which alone decides it; a
//!   function's is the kind of the type expected, through unification.
//! - **A block** is a sequence: a binding for each statement, under the
//!   names before it, then its value under all of them. A binding with a
//!   written type is of a hole for that type; one with none, and a
//!   statement whose value is discarded, are of a type hole its value
//!   decides: the value is read with no type expected
//!   (`Reading::Inferred`), and the type hole is of a sort written at the
//!   statement's own place. The names after a binding are bound to the
//!   hole of what it gives its name (`holes.rs`, `Stands::Binding`). The
//!   statements from a binding by a pattern on are a part of the block
//!   (`Reading::Rest`), written once the statements before it are
//!   checked, since what the pattern takes apart may wait on them: the
//!   binding is statements that take a value apart (`patterns.rs`,
//!   `bound`), then the rest of the block. A statement whose value writes a
//!   variable around it, holds a jump of a loop, or is a `loop`, is the
//!   entry of a label, whose body is the rest of the block (`joins.rs`,
//!   `labelled`). A block read as an end hands its value on as its ends
//!   say, its last expression an end, and so is the rest of it from a
//!   binding by a pattern.
//!
//! - **A lambda** is read against the type expected: its head, read with
//!   `Final`, is a function type, of whose kind the lambda is, and its
//!   parameters are placed on that type's binders as a call's entries are
//!   (`entries.rs`, `placed`). Each binder's type is a hole the lambda does
//!   not write, of the sort written at its parameter, under the binders
//!   before it, which the checker's comparison of the lambda with the type
//!   expected decides; a binder no parameter names has no name. Its
//!   body is a hole under all of them. A parameter that is a pattern is a
//!   binder with no name, taken apart at the head of the body by the
//!   decision tree (`patterns.rs`, `parameter_taken`): the body is then a
//!   part of its own (`Reading::Patterned`, `lambda_body`), written once
//!   the lambda is checked and its binders' types told.
//!
//! - **A block with no value** is the value of the type expected with
//!   every entry left out (`language/syntax.md`, Blocks), read off a hole
//!   of its own (`Reading::NoValue`) once the head of that type is known:
//!   the tuple of a tuple type, the one constructor of a `type` that has
//!   one, `.()` of `Unit`. Where nothing tells the type, it is `Unit`, the
//!   default in the last stage. At a type with no such value the value is
//!   left out (`Left::NoValue`), which only a contradiction of the
//!   hypotheses in scope decides.
//!
//! - **A function inside a body** (`language/syntax.md`, Functions) is a
//!   function of a declared type, checked and never inferred: its type is
//!   its signature, which its hole's type is required to be, as a tuple's
//!   own type is (`tuples.rs`). One that calls itself is a function over a
//!   join point of its body (`joins.rs`).
//!
//! Time: O(the binders, or the statements), a hole for each part.

use luminus_checker::{
    Comparison, FoundKind, KindAt, KindRead, KindSiteDescribed, KindSiteMade, Scope, SolutionNode,
    TupleExpected, Wrong, kind_read, tuple_expected, type_former, value_at,
};
use luminus_rules::{
    Acting, Action, Array, ContentOrder, Datum, DecidedHole, Feature, Hole, Refusal, Rules, Within,
    ask, decide, hole, indices, post, require, waits,
};
use luminus_structures::Handle;
use luminus_syntax::{Expression, Node, Pattern, StatementForm};
use luminus_terms::{Bound, Class, Kind, Kinded, Name, SourcePlace, Term};

use crate::Elaborating;
use crate::features::entries::{Callee, Leaving, Naming, One, arguments, constructor_applied};
use crate::features::joins::{
    Entry, Inner, Kept, Written, calls_itself, ended, joined, labelled, labels,
};
use crate::features::names::{only_constructor, unit_written};
use crate::features::{
    At, BinderHoles, at, binders, binders_holed, function_type_kind_hole, kind_hole, left_out,
    node_kinds, part, patterns, written,
};
use crate::holes::{
    Elaborate, KindOf, Left, Local, Locals, Reading, Stands, TypeOfHole, made, made_decided,
    made_giving,
};
use crate::marks::{Marking, marking};

pub struct Functions;
impl Feature for Functions {}

node_kinds!(
    Functions: FunctionSignature,
    FunctionValue,
    MarkedSignature,
    MarkedValue,
    BlockForm,
    BlockRestForm,
    BlockEndForm,
    NoValueForm,
    LambdaForm,
    LambdaBodyForm
);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Functions, R>,
) -> Within<'w, Elaborating<'b>, Functions, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<FunctionSignature, _, _, _>(function_signature)
        .perform_for::<FunctionValue, _, _, _>(function_value)
        .perform_for::<MarkedSignature, _, _, _>(marked_signature)
        .perform_for::<MarkedValue, _, _, _>(marked_value)
        .perform_for::<BlockForm, _, _, _>(block)
        .perform_for::<BlockRestForm, _, _, _>(block)
        .perform_for::<BlockEndForm, _, _, _>(block)
        .perform_for::<NoValueForm, _, _, _>(no_value)
        .perform_for::<LambdaForm, _, _, _>(lambda)
        .perform_for::<LambdaBodyForm, _, _, _>(lambda_body)
        .perform(find_kind)
}

/// The kind of a function type that writes no mark, written into its kind
/// hole (`language/theory.md`, Three kinds of function): an action, since
/// it fills the hole; the checker only reads the classes the rule reads
/// (`luminus_checker::kind_read`). Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FindKind(pub(crate) Handle<(Scope, Term, DecidedHole)>);

impl Action for FindKind {
    type Owner = Functions;
}

impl Elaborating<'_> {
    /// That the kind hole `hole` of the function type `term`, written at
    /// `scope`, is found by the language's rule.
    pub(crate) fn kind_found(&self, scope: Scope, term: Term, hole: DecidedHole) -> FindKind {
        FindKind(self.kinds.intern((scope, term, hole)))
    }
}

/// The kind the language gives a function type that writes no mark:
/// erased where its result is a type, or where its result is of class
/// `ghost` and no binder makes it run; it runs otherwise. Where its
/// classes read one another through a `type` of the block, the least that
/// agrees with them.
#[waits]
fn find_kind<'w, 'b>(
    action: FindKind,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let (scope, term, hole) = *world.kinds.get(action.0);
    let kind = kind_by_rule(kind_read(checker.asked_at(scope, term), checker).await?);
    decide(acting, hole, checker.solved(SolutionNode::Kind(kind))).await;
    Ok(())
}

/// The kind at a site of the block (`KindAt`), by the language's rule, from
/// the classes of the function type whose kind it is: a question, so the
/// class of a `type` that reads it, and that it reads, settle together at
/// the least that agrees.
#[waits]
pub(crate) fn kind_at<'w, 'b>(
    question: KindAt,
    world: &'w Elaborating<'b>,
) -> Result<FoundKind, Refusal> {
    let checker = &world.world;
    let (made, term) = checker
        .kind_sites
        .get(&question.0)
        .expect("a kind site is kept where it is made");
    let scope = checker.kind_sites_made.get(made).scope;
    let read = kind_read(checker.asked_at(scope, term), checker).await?;
    Ok(FoundKind(kind_by_rule(read)))
}

/// The language's rule of the kind of a function type that writes no mark
/// (`language/theory.md`, Three kinds of function): erased where its result
/// is a type, or where its result is of class `ghost` and no binder makes
/// it run; it runs otherwise.
fn kind_by_rule(read: KindRead) -> Kind {
    match read {
        KindRead::ResultIsAType => Kind::Erased,
        KindRead::Classes {
            binder_used_once,
            result_ghost,
        } => match result_ghost && !binder_used_once {
            true => Kind::Erased,
            false => Kind::Runs,
        },
    }
}

/// A lambda, over the binders of the function type expected of it.
#[waits]
pub(crate) fn lambda<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Lambda { parameters, body } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let parameters = Array::of(parameters, world);
    let checker = &world.world;
    let Some(expected) = crate::features::expected(at, world).await? else {
        return Err(at.fault(world, Wrong::Unwritten("a lambda with no type expected")));
    };
    let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
    let Some(type_) = luminus_checker::callee_type(asked, expected, checker).await? else {
        let wrong = Wrong::Unwritten("a lambda where no function type is expected");
        return Err(at.fault(world, wrong));
    };
    // Its binders are named where the type expected is written.
    let binders = crate::holes::binders_written(acting, (at.scope, expected), at.place(), world)
        .await?
        .unwrap_or(crate::holes::Binders::of(type_.binders()));
    // The parameter of each binder, placed as a call's entries are.
    let (named, filled) = {
        let binders: Vec<_> = binders.each(world).collect();
        let signs: Vec<crate::features::entries::Sign<'_>> = binders
            .iter()
            .map(|&(binder, name)| crate::features::entries::Sign {
                name,
                implicit: binder.default != luminus_terms::Default::Written,
            })
            .collect();
        let callee = (
            crate::features::entries::Callee::Erased,
            crate::features::entries::One::ByPlace,
        );
        let filled = crate::features::entries::placed(at, parameters.read(world), &signs, callee)
            .map_err(|(wrong, _)| at.fault(world, Wrong::Entries(wrong)))?;
        let named: Vec<_> = binders
            .iter()
            .map(|(binder, _)| (binder.mark, binder.constant))
            .collect();
        (Array::of(named, world), Array::of(filled, world))
    };
    let mut written_binders: Array<luminus_terms::Binder> = Array::new();
    // The parameters that are patterns, each with the level of its binder.
    let mut patterns: Array<(u32, Node)> = Array::new();
    let (mut scope, mut locals) = (at.scope, at.locals);
    for index in indices(0..named.len()) {
        let name = match filled.read(world)[index] {
            None => None,
            Some(node) => match at.statement.pattern(node) {
                Pattern::Name(name) => Some(name),
                Pattern::Hole => None,
                _ => {
                    let level = checker.scope_depth(scope);
                    patterns = patterns.with((level, node), world);
                    None
                }
            },
        };
        // A type the lambda does not write, of the sort written at its
        // parameter, or at the lambda for a binder no parameter names.
        let left_out = crate::holes::Stands::LeftOut {
            statement: at.index,
            node: at.node,
            left: crate::holes::Left::Binder {
                index: index as u32,
                within: at.hole,
            },
            locals: at.locals,
        };
        let written_at = filled.read(world)[index].unwrap_or(at.node);
        let stands = crate::holes::Stands::Unwritten {
            of: world.stands.intern(left_out),
            place: crate::holes::place_of(at.index, written_at),
            told: false,
        };
        let hole = crate::holes::made(acting, stands, (scope, TypeOfHole::None), world).await?;
        let type_ = At { locals, ..at }.mention(world, hole)?;
        let value = value_at(checker.asked_at(scope, type_), type_, checker).await?;
        let (mark, constant) = named.read(world)[index];
        let text = name.map(|name| checker.growing().name(at.statement.token_text(name)));
        written_binders = written_binders.with(
            luminus_terms::Binder {
                type_,
                name: text,
                mark,
                constant,
                default: luminus_terms::Default::Written,
            },
            world,
        );
        scope = checker.scope_bound(scope, value, mark);
        locals = world.locals_with(locals, &[name]);
    }
    // A body after parameters that are patterns is a part of its own,
    // written once the lambda is checked and its binders' types told
    // (`lambda_body`).
    let reading = match patterns.is_empty() {
        true => Reading::Value,
        false => Reading::Patterned(world.patterned.intern(patterns.read(world).into())),
    };
    let node = match reading {
        Reading::Patterned(_) => at.node,
        _ => body,
    };
    let (_, body) = part(
        (at, acting),
        (node, reading),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let written = checker.growing();
    let term = written.function(type_.kind.written(), written_binders.read(world), body);
    crate::features::written(at, term, acting, world).await
}

/// A lambda's body after its parameters that are patterns: each a binding
/// by the pattern at the head of the body (`language/syntax.md`, Lambdas),
/// of the type of the body there, taken apart by the decision tree
/// (`patterns.rs`, `parameter_taken`), then the body.
#[waits]
pub(crate) fn lambda_body<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let (Expression::Lambda { body, .. }, Reading::Patterned(patterns)) =
        (at.statement.expression(at.node), at.reading)
    else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let patterns = Array::of(world.patterned.get(patterns).iter().copied(), world);
    let of = world.stands.intern(Stands::Node {
        statement: at.index,
        node: at.node,
        reading: at.reading,
        locals: at.locals,
    });
    let unwritten = Stands::Unwritten {
        of,
        place: at.place(),
        told: false,
    };
    let rest = made(acting, unwritten, (at.scope, TypeOfHole::None), world).await?;
    let mut statements: Array<Sequenced> = Array::new();
    let mut names: Array<Option<Name>> = Array::new();
    let (mut scope, mut locals) = (at.scope, at.locals);
    for index in indices(0..patterns.len()) {
        let parameter = patterns.read(world)[index];
        let taken =
            patterns::parameter_taken((at, acting), parameter, (scope, rest), world).await?;
        scope = taken.scope;
        locals = world.locals_with(locals, taken.names.read(world));
        statements = statements.extended(taken.statements.read(world).iter().copied(), world);
        let texts: Vec<Option<Name>> = taken
            .names
            .read(world)
            .iter()
            .map(|&name| text(at, name, world))
            .collect();
        names = names.extended(texts, world);
    }
    let (_, body) = part(
        (at, acting),
        (body, Reading::Value),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let written = world.world.growing();
    let term = written.sequence(&bounds(statements, world), names.read(world), body);
    crate::features::written(at, term, acting, world).await
}

/// The statements of a sequence `statements` are, as the store writes
/// them.
fn bounds(statements: Array<Sequenced>, world: &Elaborating<'_>) -> Vec<Bound> {
    statements
        .read(world)
        .iter()
        .map(|&statement| match statement {
            Sequenced::Bind((type_, mark, constant, value)) => Bound::Bind {
                type_,
                mark,
                constant,
                value,
            },
            Sequenced::Label(type_, value, count) => Bound::Join {
                type_,
                value,
                ends: luminus_terms::JoinEnds::Rest(count),
            },
            Sequenced::Take(taking) => Bound::Take {
                value: taking.value,
                type_: taking.type_,
                constructor: taking.constructor,
                count: taking.count,
                hypotheses: taking.hypotheses.read(world).to_vec(),
                others: taking.others.read(world).to_vec(),
                default: taking.default,
            },
            Sequenced::Open { value, count } => Bound::Open { value, count },
            Sequenced::Join { type_, value } => Bound::Join {
                type_,
                value,
                ends: luminus_terms::JoinEnds::Order(Vec::new()),
            },
        })
        .collect()
}

#[waits]
pub(crate) fn function_signature<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = signature((at, acting), (at.node, None), world).await?;
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn function_value<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let whole = at.whole_value(world);
    let term = value((at, acting), (at.node, None, whole), world).await?;
    written(at, term, acting, world).await
}

/// A signature under a mark is that of a function written with its body,
/// whose kind the mark states (`block.rs`, `type_node`).
#[waits]
pub(crate) fn marked_signature<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Marking::Kind(kind, function) = marking(at.statement, at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let term = signature((at, acting), (function, Some(kind)), world).await?;
    written(at, term, acting, world).await
}

/// A value under a mark, as the mark reads (`marks.rs`): a sort of its
/// class; a function of its kind; a type the mark changes nothing of,
/// which the checker's rule says (`MarkInside`). A `type` nothing binds, a
/// value the checker computes, and a mark on a `_` are counted apart.
#[waits]
pub(crate) fn marked_value<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    match marking(at.statement, at.node) {
        Marking::Kind(kind, function) => {
            let whole = at.whole_value(world);
            let term = value((at, acting), (function, Some(kind), whole), world).await?;
            written(at, term, acting, world).await
        }
        Marking::Sort { class, lowest, .. } => {
            let term = crate::features::sort_written(at, class, lowest, world);
            written(at, term, acting, world).await
        }
        // A mark on a `_` states the class of a hole, which the checker's
        // values do not hold open yet (`scratchpad/kernel-on-machine/
        // design.md`, Question: the class of a sort at a hole).
        Marking::Holding {
            constant: false,
            operand,
            ..
        } if at.statement.kind(operand) == luminus_syntax::NodeKind::Hole => {
            Err(at.fault(world, Wrong::Unwritten("a mark on a `_`")))
        }
        Marking::Holding {
            class,
            constant: false,
            operand,
        } => {
            let typed = match at.type_ {
                Some(type_) => TypeOfHole::Given(type_),
                None => TypeOfHole::None,
            };
            let (_, term) = part(
                (at, acting),
                (operand, at.reading),
                (at.scope, at.locals, typed),
                world,
            )
            .await?;
            written(at, term, acting, world).await?;
            let checker = &world.world;
            ask(checker.mark_inside(checker.asked_at(at.scope, term), class)).await
        }
        // `constant` stands at the head of the type of a binder.
        Marking::Holding { constant: true, .. } => Err(at.fault(world, Wrong::MarkDoesNotFit)),
        Marking::Type(..) => Err(at.fault(world, Wrong::Unwritten("a `type` nothing binds"))),
        Marking::Constant(_) => {
            Err(at.fault(world, Wrong::Unwritten("a value the checker computes")))
        }
        Marking::Plain => Err(at.fault(world, Wrong::Malformed)),
    }
}

/// The kind a function or a function type writes, or, where it writes
/// none, a hole for it, the kind of `of`.
#[waits]
fn kind_of<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (marked, of): (Option<Kind>, KindOf),
    world: &'w Elaborating<'b>,
) -> Result<Kinded<luminus_rules::Hole>, Refusal> {
    match marked {
        Some(kind) => Ok(Kinded::Is(kind)),
        None => Ok(Kinded::Waits(kind_hole((at, acting), of, world).await?)),
    }
}

/// The parts of a function as written.
struct Parts {
    label: Option<luminus_syntax::Token>,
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
        return Err(at.fault(world, Wrong::Malformed));
    };
    Ok(Parts {
        label: name,
        binders: Array::of(binders, world),
        result,
        body,
    })
}

/// The function type the function `function` of `at`'s statement writes,
/// of the kind `marked`, or a kind hole.
#[waits]
fn signature<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (function, marked): (Node, Option<Kind>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Parts {
        binders: nodes,
        result,
        ..
    } = function_of(at, function, world)?;
    let result_written = result.is_some();
    let first = world.locals(at.locals).len() as u32;
    let (binders, scope, locals) =
        binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let result = match result {
        Some(result) => {
            part(
                (at, acting),
                (result, Reading::Result(first)),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?
            .1
        }
        None => unit_written(at, world)?,
    };
    // A kind nobody wrote is a site of the block: a name, which no rule
    // tells, asked of the block (`KindAt`). A function with no value,
    // where nothing is expected of it, runs.
    let (kind, site) = match (marked, result_written) {
        (Some(kind), _) => (Kinded::Is(kind), None),
        (None, false) => (Kinded::Is(Kind::Runs), None),
        (None, true) => {
            let made = world.world.kind_sites_made.intern(KindSiteMade {
                place: crate::holes::place_of(at.index, at.node),
                scope: at.scope,
            });
            let site: luminus_rules::Name = hole(acting, KindSiteDescribed(made)).await;
            (Kinded::Waits(site.hole()), Some((site, made)))
        }
    };
    let term = world
        .world
        .growing()
        .function_type(kind, binders.read(world), result);
    if let Some((site, made)) = site {
        world.world.kind_sites.fill(site, (made, term));
    }
    Ok(term)
}

/// The function `function` of `at`'s statement as a value, of the kind
/// `marked`, or a kind hole; `whole` where it is the whole value of its
/// definition. With no body it is its function type.
#[waits]
fn value<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (function, marked, whole): (Node, Option<Kind>, bool),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Parts {
        label,
        binders: nodes,
        result,
        body,
    } = function_of(at, function, world)?;
    let Some(body) = body else {
        return signature((at, acting), (function, marked), world).await;
    };
    if !whole {
        let function = Inner {
            function,
            label,
            binders: nodes,
            result,
            body,
            marked,
        };
        return inner((at, acting), function, world).await;
    }
    let (binders, scope, locals) =
        binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let (_, body) = part(
        (at, acting),
        (body, Reading::Value),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let kind = kind_of((at, acting), (marked, KindOf::Function), world).await?;
    let written = world.world.growing();
    Ok(written.function(kind, binders.read(world), body))
}

/// The term a function inside a body writes: the function, whose hole's
/// type is required to be its signature; where its body calls it, the
/// function over a join point of its body.
#[waits]
pub(crate) fn inner<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    inner: Inner,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let first = world.locals(at.locals).len() as u32;
    let (binders, holes, scope, locals) =
        binders_holed((at, acting), inner.binders, (at.scope, at.locals), world).await?;
    let (result_hole, result) = match inner.result {
        Some(result) => {
            part(
                (at, acting),
                (result, Reading::Result(first)),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?
        }
        // A function with no `->` gives `Unit`: a hole of its own told it,
        // which a join point mentions again as any result.
        None => {
            let unit = unit_written(at, world)?;
            let of = crate::holes::Stands::Node {
                statement: at.index,
                node: inner.function,
                reading: Reading::Value,
                locals,
            };
            let place = crate::holes::place_of(at.index, inner.function);
            let hole = crate::holes::told(acting, (of, place), (scope, unit), world).await?;
            (hole, At { locals, ..at }.mention(world, hole)?)
        }
    };
    // Where a function type is expected, a function that writes no kind
    // has the kind of that type; where none is, the language's rule finds
    // it from its signature (`language/theory.md`, Three kinds of
    // function). Its signature is of its kind.
    let alone = matches!(at.reading, Reading::Inferred | Reading::Subject);
    // A function with no value, where nothing is expected of it, runs.
    let (kind, found) = match (inner.marked, inner.result, alone) {
        (Some(kind), _, _) => (Kinded::Is(kind), None),
        (None, None, true) => (Kinded::Is(Kind::Runs), None),
        (None, _, true) => {
            let hole = function_type_kind_hole((at, acting), world).await?;
            (Kinded::Waits(hole.hole()), Some(hole))
        }
        (None, _, false) => (
            Kinded::Waits(kind_hole((at, acting), KindOf::Function, world).await?),
            None,
        ),
    };
    let written = checker.growing();
    let signature = written.function_type(kind, binders.read(world), result);
    if let Some(hole) = found {
        post(world.kind_found(at.scope, signature, hole)).await;
    }
    // Checked and never inferred: its type is its signature.
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let type_ = at.mention(world, type_hole)?;
    let asked = at.standing(world, checker.asked_at(at.scope, type_));
    let hole_type = value_at(asked, type_, checker).await?;
    // Its result is in its signature and in no part of its term: the
    // signature is checked as a type, which asks each node it writes.
    let declaring = at.standing(world, checker.asked_at(at.scope, signature));
    ask(checker.infer(declaring)).await?;
    let declared = value_at(declaring, signature, checker).await?;
    let same = (asked.context(), hole_type, declared, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    // Checked and never inferred: its signature is the type it is found
    // of (`holes.rs`, `found_written`).
    crate::holes::found_written(acting, (at, Some(signature)), world).await?;
    let body = match calls_itself(at.statement, inner) {
        false => {
            let (_, body) = part(
                (at, acting),
                (inner.body, Reading::Value),
                (scope, locals, TypeOfHole::Made),
                world,
            )
            .await?;
            body
        }
        true => {
            // The holes of its signature are mentioned again under a
            // renaming.
            let mut renamable = Array::new();
            for index in indices(0..holes.len()) {
                let holes = holes.read(world)[index];
                let type_ = crate::holes::renamable(acting, holes.type_, world).await?;
                let default = match holes.default {
                    Some(default) => Some(crate::holes::renamable(acting, default, world).await?),
                    None => None,
                };
                renamable = renamable.with(BinderHoles { type_, default }, world);
            }
            let result = crate::holes::renamable(acting, result_hole, world).await?;
            let written_inner = Written {
                holes: renamable,
                binders,
                result,
                kind,
            };
            joined((at, acting), inner, written_inner, (scope, locals), world).await?
        }
    };
    Ok(written.function(kind, binders.read(world), body))
}

/// A binding of a sequence as written: its type, mark, whether it is a
/// key, and its value.
pub(crate) type Binding = (Term, Option<Class>, bool, Term);

/// A statement of a block as written: a binding, or what a binding by a
/// pattern writes (`patterns.rs`, `bound`): a statement that takes a value
/// apart, one that opens a tuple into its fields, and the join point of a
/// body two of its leaves take, of its type and its function.
#[derive(Clone, Copy)]
pub(crate) enum Sequenced {
    Bind(Binding),
    Take(Taking),
    Open {
        value: Term,
        count: u32,
    },
    /// A label: its type, its entry and how many parameters it has
    /// (`joins.rs`, `labelled`).
    Label(Term, Term, u32),
    Join {
        type_: Term,
        value: Term,
    },
}

/// A statement that takes `value` apart, of the constructor `constructor`
/// of its type, binding `count` names, its fields then one for each of
/// `hypotheses`; the other constructors' branches, and the default's; and
/// the type of the sequence, under the names before it.
#[derive(Clone, Copy)]
pub(crate) struct Taking {
    pub value: Term,
    pub type_: Term,
    pub constructor: u32,
    pub count: u32,
    pub hypotheses: Array<Term>,
    pub others: Array<(u32, luminus_terms::Branch)>,
    pub default: Option<luminus_terms::Branch>,
}

#[waits]
pub(crate) fn block<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = block_written((at, acting), world).await?;
    written(at, term, acting, world).await
}

/// The value of a block with no value: the value of the type expected of
/// it with every entry left out.
#[waits]
pub(crate) fn no_value<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let checker = &world.world;
    let type_ = at.mention(world, type_hole)?;
    // Where nothing tells the type, it is `Unit`.
    let unit = unit_written(at, world)?;
    post(world.own_type(at.scope, type_, unit)).await;
    let asked = checker.asked_at(at.scope, type_);
    let expected = value_at(asked, type_, checker).await?;
    let term = match tuple_expected(asked, expected, checker).await? {
        TupleExpected::Tuple(binders) => {
            // Its entries are named where the type expected is written.
            let read = (at.scope, expected);
            let binders = crate::holes::binders_written(acting, read, at.place(), world)
                .await?
                .unwrap_or(crate::holes::Binders::of(binders));
            let filling = (binders, Array::new(), None, 0);
            let naming = (Naming::Callee(Callee::Erased), One::ByPlace, Leaving::Found);
            let fields = arguments((at, acting), filling, naming, world).await?;
            checker.growing().tuple(fields.read(world))
        }
        TupleExpected::Row => {
            let wrong = Wrong::Unwritten("a tuple of the record a proof of an equality stands for");
            return Err(at.fault(world, wrong));
        }
        TupleExpected::Neither => {
            let sort = checker.growing().sort_at(None, None);
            let former = type_former(checker.asked_at(at.scope, sort), expected, checker).await?;
            match former.and_then(|former| only_constructor(former, world)) {
                Some(name) => {
                    let entries = (name, Array::new());
                    constructor_applied((at, acting), entries, expected, world).await?
                }
                None => {
                    let left = (at.node, Left::NoValue);
                    left_out((at, acting), left, (at.scope, at.locals), world).await?
                }
            }
        }
    };
    written(at, term, acting, world).await
}

/// The sequence a block writes.
#[waits]
fn block_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Expression::Block { items, has_value } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let ends = at.reading.ends();
    let items = Array::of(items, world);
    // Every item of a block with no value is a statement.
    let count = items.len() - usize::from(has_value);
    // Read as the rest of a block, from the binding by a pattern there.
    let from = match at.reading {
        Reading::Rest(from, _) => from as usize,
        _ => 0,
    };
    let mut bindings: Array<Sequenced> = Array::new();
    let mut names: Array<Option<Name>> = Array::new();
    let (mut scope, mut locals) = (at.scope, at.locals);
    let mut rest = None;
    for index in indices(from..count) {
        let item = items.read(world)[index];
        if patterns::by_pattern(at.statement, item) {
            // The statements from a binding by a pattern on are a part of
            // their own, written once those before are checked: what the
            // pattern takes apart may wait on them.
            if index != from || at.reading != Reading::Rest(from as u32, ends) {
                let reading = Reading::Rest(index as u32, ends);
                let (_, part) = part(
                    (at, acting),
                    (at.node, reading),
                    (scope, locals, TypeOfHole::Made),
                    world,
                )
                .await?;
                rest = Some(part);
                break;
            }
            let taken = patterns::bound((at, acting), item, (scope, locals), world).await?;
            scope = taken.scope;
            locals = pattern_locals(locals, taken, world);
            bindings = bindings.extended(taken.statements.read(world).iter().copied(), world);
            let texts: Vec<Option<Name>> = taken
                .names
                .read(world)
                .iter()
                .map(|&name| text(at, name, world))
                .collect();
            names = names.extended(texts, world);
            continue;
        }
        if let Some(entry) = label_entry(at, item, locals, world) {
            // The rest of the block is the body of a label, which the
            // statement's value calls at its ends (`joins.rs`).
            let entry = entry_typed((at, acting), (item, entry), (scope, locals), world).await?;
            let rest = Array::of(items.read(world)[index + 1..].iter().copied(), world);
            let (type_, value, count, tokens, after, after_locals) =
                labelled((at, acting), (entry, rest), (scope, locals), world).await?;
            bindings = bindings.with(Sequenced::Label(type_, value, count), world);
            names = names.with(None, world);
            let texts: Vec<Option<Name>> = tokens
                .read(world)
                .iter()
                .map(|&name| text(at, name, world))
                .collect();
            names = names.extended(texts, world);
            (scope, locals) = (after, after_locals);
            continue;
        }
        let (binding, local, after) = statement((at, acting), item, (scope, locals), world).await?;
        scope = after;
        locals = world.locals_then(locals, &[local]);
        bindings = bindings.with(Sequenced::Bind(binding), world);
        names = names.with(text(at, local.name(), world), world);
    }
    let result = match rest {
        Some(rest) => rest,
        // A block with no value is the value of its type with every entry
        // left out (`no_value`): where nothing is expected of
        // it, `Unit`'s, at once.
        None if !has_value => {
            if matches!(at.reading, Reading::Inferred | Reading::Subject) {
                unit_required(at, world).await?;
            }
            // At an end, it is handed on as any value there, where a value
            // is taken.
            let to = ends.map(|ends| world.ends.get(ends).to);
            let value = match to.is_none_or(|to| to.takes_value()) {
                true => Some(
                    part(
                        (at, acting),
                        (at.node, Reading::NoValue),
                        (scope, locals, TypeOfHole::Made),
                        world,
                    )
                    .await?
                    .1,
                ),
                false => None,
            };
            match (to, value) {
                (Some(to), value) => {
                    let end = At {
                        scope,
                        locals,
                        ..at
                    };
                    ended(end, to, value, world)?
                }
                (None, Some(value)) => value,
                (None, None) => return Err(at.fault(world, Wrong::Malformed)),
            }
        }
        None => {
            let last = items.read(world)[count];
            // The last expression of an end is an end. A block with no
            // statement only groups (`language/values.md`, Hoisting): its
            // value is read as the block is, where no type is expected of
            // it or it is an operand of a proposition over numbers.
            let reading = match (ends, at.reading) {
                (Some(ends), _) => Reading::End(ends),
                (None, reading @ (Reading::Subject | Reading::OverNumbers)) if count == 0 => {
                    reading
                }
                (None, _) => Reading::Value,
            };
            let (_, result) = part(
                (at, acting),
                (last, reading),
                (scope, locals, TypeOfHole::Made),
                world,
            )
            .await?;
            result
        }
    };
    if bindings.is_empty() {
        return Ok(result);
    }
    let statements = bounds(bindings, world);
    let written = world.world.growing();
    Ok(written.sequence(&statements, names.read(world), result))
}

/// The names `locals`, with those a binding by a pattern binds, `taken`,
/// after them: the first holds the hole of the value the binding takes
/// apart, its subject, where the first statement writes one, so the
/// search for tokens counts the binding (`tokens.rs`, `spent`).
fn pattern_locals(locals: Locals, taken: patterns::TakenApart, world: &Elaborating<'_>) -> Locals {
    let first = match taken.statements.read(world).first() {
        Some(Sequenced::Take(taking)) => Some(taking.value),
        Some(Sequenced::Open { value, .. }) => Some(*value),
        Some(Sequenced::Bind((_, _, _, value))) => Some(*value),
        _ => None,
    };
    let subject = first.and_then(|value| match world.world.growing().form(value) {
        luminus_terms::Form::Unknown { unknown, .. } => Some(unknown),
        _ => None,
    });
    let more: Vec<Local> = taken
        .names
        .read(world)
        .iter()
        .enumerate()
        .map(|(index, &name)| Local::Value {
            name,
            type_: None,
            key: false,
            value: subject.filter(|_| index == 0),
        })
        .collect();
    world.locals_then(locals, &more)
}

/// That the type of the node of `at` is `Unit`.
#[waits]
fn unit_required<'w, 'b>(at: At<'b>, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let checker = &world.world;
    let unit = unit_written(at, world)?;
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let type_ = at.mention(world, type_hole)?;
    let asked = at.standing(world, checker.asked_at(at.scope, type_));
    let type_ = value_at(asked, type_, checker).await?;
    let unit = value_at(checker.asked_at(at.scope, unit), unit, checker).await?;
    let same = (
        asked.context(),
        type_,
        unit,
        luminus_checker::Comparison::Same,
    );
    luminus_rules::require(checker.converts(asked, same), ()).await;
    Ok(())
}

/// The name of a binder of the store that grows `name`, a token of `at`'s
/// statement, gives it.
fn text(at: At<'_>, name: Option<luminus_syntax::Token>, world: &Elaborating<'_>) -> Option<Name> {
    name.map(|name| world.world.growing().name(at.statement.token_text(name)))
}

/// The binding the statement `item` of a block of `at`'s statement writes,
/// at `scope` with the names `locals`, the name it binds and the scope
/// after it. Its type hole is made first, then the hole of what it gives
/// its name, under the name, then its value's hole, whose question has
/// the elaborator write what the binding gives (`holes.rs`, `Give`): the
/// scope after binds the name to that hole, so a hole made after the
/// binding is made at once, and only what reads the name waits on it.
#[waits]
fn statement<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    item: Node,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(Binding, Local, Scope), Refusal> {
    let source = at.statement;
    if let StatementForm::Write { name, steps, value } = source.statement(item) {
        return write(
            (at, acting),
            (item, name, steps, value),
            (scope, locals),
            world,
        )
        .await;
    }
    let (name, declared, value) =
        bound_parts(source, item).map_err(|wrong| at.fault(world, wrong))?;
    let (reading, mark, constant, type_cell) = binding_type(
        (at, acting),
        (item, declared, value),
        (scope, locals),
        world,
    )
    .await?;
    let local = Local::Value {
        name,
        type_: Some(type_cell),
        key: constant,
        value: None,
    };
    bound_as(
        (at, acting),
        (item, value, reading),
        (mark, constant, type_cell),
        (scope, locals),
        local,
        world,
    )
    .await
}

/// What the statement `item`, which binds a value or drops it, writes: the
/// name it binds, its declared type and its value.
fn bound_parts(
    source: luminus_syntax::Statement<'_>,
    item: Node,
) -> Result<(Option<luminus_syntax::Token>, Option<Node>, Node), Wrong> {
    match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type,
            value,
            attributes: None,
            public: false,
        } => Ok((Some(name), declared_type, value)),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Name(name) => Ok((Some(name), None, value)),
            Pattern::Hole => Ok((None, None, value)),
            _ => Err(Wrong::Unwritten("a binding by a pattern")),
        },
        StatementForm::Binding { .. } => Err(Wrong::Unwritten("a binding by a pattern")),
        StatementForm::Expression(value) => Ok((None, None, value)),
        _ => Err(Wrong::Malformed),
    }
}

/// The parts of the statement `item` of the block of `at` where it is the
/// entry of a label (`joins.rs`, `labels`), at the names `locals`: the
/// name it binds, its declared type and its value.
fn label_entry(
    at: At<'_>,
    item: Node,
    locals: Locals,
    world: &Elaborating<'_>,
) -> Option<(Option<luminus_syntax::Token>, Option<Node>, Node)> {
    let parts = bound_parts(at.statement, item).ok()?;
    labels(at.statement, parts.2, world.locals(locals)).then_some(parts)
}

/// The entry of a label the statement `item` of the block of `at` is,
/// `parts` what it writes, at `scope` with the names `locals`: its value,
/// and where it binds the value, by a name or a type, the type hole of the
/// value, as a binding has. A statement that drops its value binds none.
#[waits]
fn entry_typed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (item, (name, declared, value)): (Node, (Option<luminus_syntax::Token>, Option<Node>, Node)),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<Entry, Refusal> {
    if name.is_none() && declared.is_none() {
        return Ok(Entry { value, kept: None });
    }
    let (_, mark, constant, type_) = binding_type(
        (at, acting),
        (item, declared, value),
        (scope, locals),
        world,
    )
    .await?;
    let kept = Kept {
        name,
        type_,
        mark,
        constant,
    };
    Ok(Entry {
        value,
        kept: Some(kept),
    })
}

/// The type hole of the binding `item`, of the value `value` and the
/// declared type `declared`, at `scope` with the names `locals`, how its
/// value is read, and its mark and whether it is a key. A binding with a
/// written type is of a hole for that type; one with none, or a statement
/// whose value is dropped, of a type hole its value decides, of a sort
/// written at the statement's own place.
#[waits]
fn binding_type<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (item, declared, value): (Node, Option<Node>, Node),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(Reading, Option<Class>, bool, Hole), Refusal> {
    let source = at.statement;
    Ok(match declared {
        Some(declared) => {
            let (mark, constant, declared) = marking(source, declared).of_binder(declared);
            let (type_cell, _) = part(
                (at, acting),
                (declared, Reading::Value),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?;
            (Reading::Value, mark, constant, type_cell)
        }
        None => {
            let place = SourcePlace {
                statement: at.index,
                node: item.word(),
            };
            let of = world
                .stands
                .intern(value_stands(at, (value, Reading::Inferred), locals));
            let unwritten = Stands::Unwritten {
                of,
                place,
                told: false,
            };
            let type_cell = made(acting, unwritten, (scope, TypeOfHole::None), world).await?;
            (Reading::Inferred, None, false, type_cell)
        }
    })
}

/// A write `mutable name = value`, the statement `item` (`language/syntax.md`,
/// Blocks): a binding of `name` again, at the type of the variable it hides,
/// whose type hole the scope keeps, written where the write stands. A write
/// through a path, of a variable whose type is no hole, or whose type reads
/// a variable written since, is counted apart.
#[waits]
fn write<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (item, name, steps, value): (
        Node,
        luminus_syntax::Token,
        luminus_syntax::Children<'b>,
        Node,
    ),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(Binding, Local, Scope), Refusal> {
    let source = at.statement;
    if steps.count() != 0 {
        return Err(at.fault(world, Wrong::Unwritten("a write through a path")));
    }
    let names = world.locals(locals);
    let text = source.token_text(name);
    let Some(level) = names.iter().rposition(|local| {
        local
            .name()
            .is_some_and(|name| source.token_text(name) == text)
    }) else {
        return Err(at.fault(world, Wrong::Unwritten("a write of what is no local")));
    };
    let Local::Value {
        type_: Some(hidden),
        name: Some(bound),
        key,
        ..
    } = names[level]
    else {
        return Err(at.fault(
            world,
            Wrong::Unwritten("a write of a variable of no type hole"),
        ));
    };
    if reaches_past(at, bound) {
        return Err(at.fault(
            world,
            Wrong::Unwritten("a write that reaches past its block"),
        ));
    }
    // The type reads the current value of each other variable written
    // (`language/syntax.md`, Writes): a variable of its scope that a write
    // of the statement hides since is read as the innermost of its name.
    // One of the name written is the variable's own earlier binding, which
    // its type does not read.
    let hidden = crate::holes::renamable(acting, hidden, world).await?;
    let checker = &world.world;
    let depth = names.len() as u32;
    let type_term = {
        let renaming: Vec<u32> = (0..level)
            .map(|before| {
                let current = names[before].name().and_then(|before_name| {
                    let text = source.token_text(before_name);
                    if text == source.token_text(bound) {
                        return None;
                    }
                    let innermost = names.iter().rposition(|later| {
                        later
                            .name()
                            .is_some_and(|later| source.token_text(later) == text)
                    })?;
                    (innermost > before && writes(source, text)).then_some(innermost)
                });
                depth - 1 - current.unwrap_or(before) as u32
            })
            .collect();
        checker
            .growing()
            .unknown(depth, hidden, &renaming)
            .map_err(|_| at.fault(world, Wrong::Malformed))?
    };
    // A type hole of the write's own scope, told the hidden variable's type.
    let place = SourcePlace {
        statement: at.index,
        node: item.word(),
    };
    let of = value_stands(at, (value, Reading::Value), locals);
    let type_cell = crate::holes::told(acting, (of, place), (scope, type_term), world).await?;
    let mark = checker.scope_mark(scope, level as u32);
    // A write of a key is a key.
    let local = Local::Value {
        name: Some(name),
        type_: Some(type_cell),
        key,
        value: None,
    };
    bound_as(
        (at, acting),
        (item, value, Reading::Value),
        (mark, key, type_cell),
        (scope, locals),
        local,
        world,
    )
    .await
}

/// Whether a write in the block of `at` to the local bound at the token
/// `bound` reaches past the block (`language/syntax.md`, Blocks, Writes):
/// the local is bound outside the block, which is no end of a loop, whose
/// join point binds what the loop writes, nor the body of the function or
/// lambda whose parameter it is, past which nothing reads it. O(the nodes of the
/// statement), only for a local bound outside the block.
fn reaches_past(at: At<'_>, bound: luminus_syntax::Token) -> bool {
    let statement = at.statement;
    let within = |node: Node| {
        let first = statement.first_token(node).index();
        (first..first + statement.token_count(node)).contains(&bound.index())
    };
    if within(at.node) || at.reading.ends().is_some() {
        return false;
    }
    let mut work = vec![statement.root()];
    while let Some(node) = work.pop() {
        let body = match statement.expression(node) {
            Expression::Function { body, .. } => body,
            Expression::Lambda { body, .. } => Some(body),
            _ => None,
        };
        if body == Some(at.node) {
            return !within(node);
        }
        work.extend(statement.children(node));
    }
    true
}

/// Whether the statement writes the name `text` anywhere.
fn writes(statement: luminus_syntax::Statement<'_>, text: &str) -> bool {
    let mut work = vec![statement.root()];
    while let Some(node) = work.pop() {
        if let StatementForm::Write { name, .. } = statement.statement(node)
            && statement.token_text(name) == text
        {
            return true;
        }
        work.extend(statement.children(node));
    }
    false
}

/// The binding of `local`, the statement `item`, of the value `value` read
/// as `reading`, marked `mark`, a key where `constant`, of the type
/// `type_cell`, a hole of `scope`, with the names `locals`.
#[waits]
#[allow(clippy::too_many_arguments)]
fn bound_as<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (item, value, reading): (Node, Node, Reading),
    (mark, constant, type_cell): (Option<Class>, bool, Hole),
    (scope, locals): (Scope, Locals),
    local: Local,
    world: &'w Elaborating<'b>,
) -> Result<(Binding, Local, Scope), Refusal> {
    let checker = &world.world;
    let type_ = At { locals, ..at }.mention(world, type_cell)?;
    let type_value = value_at(checker.asked_at(scope, type_), type_, checker).await?;
    let binding = Stands::Binding {
        statement: at.index,
        node: item,
        mark,
    };
    let bound = checker.scope_bound(scope, type_value, mark);
    let gives = made_decided(acting, binding, bound, world).await?;
    let stands = value_stands(at, (value, reading), locals);
    let value_cell = made_giving(acting, stands, (scope, type_cell, gives), world).await?;
    let value = At { locals, ..at }.mention(world, value_cell)?;
    let after = checker.scope_given(scope, (type_value, mark), gives.hole());
    let local = match local {
        Local::Value {
            name, type_, key, ..
        } => Local::Value {
            name,
            type_,
            key,
            value: Some(value_cell),
        },
        join => join,
    };
    Ok(((type_, mark, constant, value), local, after))
}

/// What the hole of the value `node` of a binding of `at`'s statement,
/// read as `reading` with the names `locals`, stands for.
fn value_stands(at: At<'_>, (node, reading): (Node, Reading), locals: Locals) -> Stands {
    Stands::Node {
        statement: at.index,
        node,
        reading,
        locals,
    }
}
