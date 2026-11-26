//! The rules every form has: a form no feature answers is refused with
//! what it is, and a form with no rule of its own for `Check` is checked
//! by inferring its type and fitting it where the type asked is. A type
//! given for a marked sort belongs to it by its class (`properties`).

use luminus_rules::{ContentOrder, Refusal, Shape, ask, require, waits};

use crate::World;
use crate::convert::Comparison;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::properties::Fit;
use crate::features::{evaluated, weak_head};
use crate::questions::{Check, Infer};
use crate::values::{FunctionKind, Node, WeakHead};
use crate::world::{Asked, Typed, Wrong};

/// A form no feature answers yet.
#[waits]
pub(crate) fn unread<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    Err(world.fault(asked, Wrong::Unread(question.1)))
}

/// A term checked by its type: what it infers fits where the type asked
/// is.
#[waits]
pub(crate) fn check_by_type<'w, 'b>(
    question: Check,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let expected = asked.expected.expect("a question to check names a type");
    let mut parts = Parts::default();
    let found = {
        let part_question = world.infer(Asked {
            expected: None,
            ..asked
        });
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let found_type = found.type_(world);
    require(
        world.converts(
            asked,
            (asked.context, found_type, expected, Comparison::Fits),
        ),
        (),
    )
    .await;
    // A type given for a marked sort belongs to it by its class.
    let head = weak_head(asked, expected, world).await?;
    if let Node::Sort {
        class: Some(sort), ..
    } = world.store.node(head)
    {
        let read = (asked.context, asked.term);
        let type_ = evaluated(asked, read, world).await?;
        require(world.fits(asked, type_, asked.context, Fit::Sort(sort)), ()).await;
    }
    let parts = place(asked, (parts, found, Stands::Value), world).await?;
    answer(asked, (parts, expected), world).await
}

/// The value of `term`, in the source and the context of `at`: for the
/// rules a language that reads holes adds (`luminus_elaboration`).
#[waits]
pub fn value_at<'w, 'b>(
    at: Asked,
    term: luminus_terms::Term,
    world: &'w World<'b>,
) -> Result<crate::values::Value, Refusal> {
    let value = evaluated(at, (at.context, term), world).await?;
    Ok(value)
}

/// What `at` answers where its term is of `type_` and uses nothing: a part
/// that stands where nothing runs.
#[waits]
pub fn typed_alone<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    answer(at, (Parts::default(), type_), world).await
}

/// That two solutions of one class are one (the language's equation):
/// two kinds are one kind; two terms, read at the scope of the class, are
/// the same value, and a hole is its mention there, each variable in
/// place, which the engine equates with a value that waits. The scope is
/// the one a solution names: a term written at a scope, then a part of a
/// value under binders, whose scope is read here (`solution_scope`); a
/// hole and a term a head over parts wrote are read at the other's. Two
/// terms written at two scopes of two depths, a term and a kind, or two
/// solutions neither of which names a scope, refuse; but two heads of one
/// key are compared by their heads alone, at the scope either names, two
/// of one head are one, and a term that reads nothing of its scope
/// (`World::reads_no_scope`), or one written at a scope as deep, is read
/// at the other's.
#[waits]
pub fn same_solutions<'w, 'b>(
    (first, second): (crate::holes::Solved, crate::holes::Solved),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    use crate::holes::SolutionNode;
    let apart = || world.block_fault(None, Wrong::Malformed);
    // Two kinds are one as conversion takes two kinds where the facts of
    // the block are told: a site is the block's to find, at its end.
    let kind_of = |solved| match world.solution(solved) {
        SolutionNode::Kind(kind) => Some(FunctionKind::Is(kind)),
        SolutionNode::KindAt(site) => Some(FunctionKind::Site(site)),
        _ => None,
    };
    match (kind_of(first), kind_of(second)) {
        (Some(one), Some(other)) => {
            let Some(need) = crate::convert::kinds_one(one, other) else {
                return Err(apart());
            };
            let Some(need) = need else { return Ok(()) };
            let ((FunctionKind::Site(site), _) | (_, FunctionKind::Site(site))) = (one, other)
            else {
                unreachable!("two kinds need nothing");
            };
            let (made, _) = world
                .kind_sites
                .get(&site)
                .expect("a kind site is kept where it is made");
            let member = world.scope_member(world.kind_sites_made.get(made).scope);
            let needs = luminus_rules::Array::new().with(need, &world.kept);
            return crate::features::conversion::needed((member, None), needs, world).await;
        }
        (Some(_), _) | (_, Some(_)) => return Err(apart()),
        _ => {}
    }
    // Two heads of one key over as many parts: the engine meets the
    // parts, and what is left to compare is what the key leaves out, the
    // level sites. A head is written with each part the lowest sort, and
    // where two heads differ beside one key they reach no variable, so
    // they read alike at the scope of either solution.
    let (heads, binders_apart) = {
        let (mut one_parts, mut other_parts) = (Vec::new(), Vec::new());
        match (
            world.solution_shape(first, &mut one_parts),
            world.solution_shape(second, &mut other_parts),
        ) {
            // Two leaves are not taken apart: conversion compares them.
            (Shape::Leaf(_), Shape::Leaf(_)) => (None, false),
            // One head: nothing is left beside the parts, whatever scope
            // each value is written at.
            (Shape::Head(one) | Shape::Leaf(one), Shape::Head(other) | Shape::Leaf(other))
                if one == other && one_parts.len() == other_parts.len() =>
            {
                return Ok(());
            }
            (Shape::Head(one) | Shape::Leaf(one), Shape::Head(other) | Shape::Leaf(other))
                if world.head_key(one) == world.head_key(other)
                    && one_parts.len() == other_parts.len() =>
            {
                (world.head_term(one).zip(world.head_term(other)), false)
            }
            (Shape::Head(one) | Shape::Leaf(one), Shape::Head(other) | Shape::Leaf(other)) => {
                (None, world.binders_apart(one, other))
            }
            _ => (None, false),
        }
    };
    if binders_apart {
        return Err(apart());
    }
    let written = |solved| match world.solution_written(solved) {
        SolutionNode::Scoped(_, scope) => Some(scope),
        _ => None,
    };
    let scope = match (written(first), written(second)) {
        // A term that reads nothing of its scope is read at the other's,
        // and so is one written at a scope as deep: a class holds them
        // where a term mentions a hole with each variable in place, which
        // reads each variable of the one as the variable of the other at
        // its place (`World::solved`).
        (Some(scope), Some(other)) if scope != other && heads.is_none() => {
            let reads_none = |solved| {
                world
                    .solution_term(solved)
                    .is_some_and(|term| world.reads_no_scope(term))
            };
            match world.scope_member(scope) == world.scope_member(other) {
                true if reads_none(first) => other,
                true if reads_none(second) => scope,
                _ if world.scope_depth(scope) == world.scope_depth(other) => scope,
                _ => return Err(apart()),
            }
        }
        (Some(scope), _) | (None, Some(scope)) => scope,
        (None, None) => match solution_scope(first, world).await? {
            Some(scope) => scope,
            None => match solution_scope(second, world).await? {
                Some(scope) => scope,
                None => return Err(apart()),
            },
        },
    };
    let depth = world.scope_depth(scope);
    let term = |solved| world.solution_term_at(solved, depth);
    let terms = match heads {
        Some((one, other)) => (Some(one), Some(other)),
        None => (term(first), term(second)),
    };
    let (Some(one), Some(other)) = terms else {
        return Err(apart());
    };
    let at = world.asked_at(scope, one);
    let one = value_at(at, one, world).await?;
    let other = value_at(at, other, world).await?;
    // Run here, not required: in the equation's run a requirement would
    // stand outside its frame and wait there for ever (`Engine.v`,
    // `opens_outside`); what the comparison tells and posts is kept with
    // the run.
    crate::features::conversion::compared_here(
        at,
        (at.context, one, other),
        (Comparison::Same, crate::convert::Levels::Told),
        world,
    )
    .await
}

/// The scope a solution names: the one it is written at, or for a part of
/// a value under binders, the scope of that value under those binders,
/// each at the type the value writes, evaluated here. None for a term a
/// head over parts wrote, which names none. O(the binders between the
/// part and a value written at a scope, each an evaluation of its type).
#[waits]
pub(crate) fn solution_scope<'w, 'b>(
    solved: crate::holes::Solved,
    world: &'w World<'b>,
) -> Result<Option<crate::holes::Scope>, Refusal> {
    use crate::holes::SolutionNode;
    // The bindings from the part out to a value that names a scope.
    let mut bindings = luminus_rules::Array::new();
    let mut at = solved;
    let mut scope = loop {
        match world.solution_written(at) {
            SolutionNode::Scoped(_, scope) => break scope,
            SolutionNode::Bound(_, binding) => {
                bindings = bindings.with(binding, world);
                at = world.binding_parts(binding).0;
            }
            _ => return Ok(None),
        }
    };
    // From the outermost binding in.
    for step in luminus_rules::indices(0..bindings.len()) {
        let binding = bindings.read(world)[bindings.len() - 1 - step];
        let (around, part, _) = world.binding_parts(binding);
        let Some(term) = world.solution_term(around) else {
            return Ok(None);
        };
        let binders = world.binders_above(term, part);
        for binder in luminus_rules::indices(0..binders.len()) {
            let (type_term, mark) = binders.read(world)[binder];
            let at = world.asked_at(scope, type_term);
            let type_ = value_at(at, type_term, world).await?;
            scope = world.scope_bound(scope, type_, mark);
        }
    }
    Ok(Some(scope))
}

/// The former at the head of `type_`, read at its weak head where `at`
/// stands, with the source it is of: a `type`, or an `external` that
/// gives a sort, applied to its arguments; none otherwise. A head that is
/// a hole waits on it.
#[waits]
pub fn type_former<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Option<crate::values::Global>, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let head = crate::features::weak_head(at, type_, world).await?;
    let store = &world.store;
    let global = match store.node(head) {
        Node::Rigid { global, .. } => return Ok(Some(global)),
        Node::Waits {
            head: crate::values::Head::Global(global, _),
            spine,
        } if store
            .eliminations(spine)
            .iter()
            .all(|elimination| matches!(elimination, crate::values::Elimination::Apply(_))) =>
        {
            global
        }
        _ => return Ok(None),
    };
    let declared = here
        .reader()
        .declaration(global)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(match declared {
        Some((luminus_terms::Declaration::External { .. }, _)) => Some(global),
        _ => None,
    })
}

/// The slot of the table of instances the binder after `before` of
/// `callee` is at, where `at` stands (`language/tokens.md`, The table of
/// instances): the trait, the former at the head of the binder's type
/// read at the values `before` of the binders before it, so a binder whose
/// declared type is a type parameter takes the trait the call gives it;
/// and the former at the head of the trait's first argument, read there;
/// with the binder's type read there. None where either head is no
/// former. Each head that is a hole is waited on.
#[waits]
pub fn binder_slot<'w, 'b>(
    at: Asked,
    (callee, before): (CalleeBinders, luminus_rules::Array<crate::values::Value>),
    world: &'w World<'b>,
) -> Result<
    Option<(
        crate::values::Global,
        crate::values::Global,
        crate::values::Value,
    )>,
    Refusal,
> {
    let closure = callee.closure(world);
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let reader = here.reader();
    let type_ = reader
        .binder_type(closure, before.read(world))
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(slot_of(at, type_, world)
        .await?
        .map(|(trait_, former)| (trait_, former, type_)))
}

/// The slot of the table of instances a declaration of the type `type_`
/// written `#[instance]` is at, where `at` stands (`language/tokens.md`,
/// The table of instances): its type read past the binders of each
/// function type, to a result that is none, then the slot that result is
/// at (`slot_of`). None where it is at none.
///
/// Time: a weak head and an evaluation of the result of each function
/// type, then what `slot_of` costs.
#[waits]
pub fn instance_slot<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Option<(crate::values::Global, crate::values::Global)>, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let reader = here.reader();
    let mut result = type_;
    let mut depth = world.depth(at.context);
    loop {
        let head = crate::features::weak_head(at, result, world).await?;
        let Node::FunctionType { closure, .. } = world.store.node(head) else {
            break;
        };
        let count = u32::try_from(reader.binders(closure)).expect("fewer than 2^32 binders");
        let variables = luminus_rules::InRun::freeze(
            reader,
            &(depth..depth + count)
                .map(|level| world.store.variable(level))
                .collect::<Vec<crate::values::Value>>(),
        );
        result = reader
            .result(closure, variables)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        depth += count;
    }
    slot_of(at, result, world).await
}

/// The slot of the table of instances `type_` is at, where `at` stands:
/// the trait, the former at its head, and the former at the head of the
/// trait's first argument. None where either head is no former. Each head
/// that is a hole is waited on.
#[waits]
pub(crate) fn slot_of<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Option<(crate::values::Global, crate::values::Global)>, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let Some(trait_) = type_former(at, type_, world).await? else {
        return Ok(None);
    };
    let head = crate::features::weak_head(at, type_, world).await?;
    let Some(argument) = here
        .reader()
        .applied(head)
        .and_then(|(_, _, arguments)| arguments.first().copied())
    else {
        return Ok(None);
    };
    Ok(type_former(at, argument, world)
        .await?
        .map(|former| (trait_, former)))
}

/// What the head of a type plays to a form of the source chosen by it
/// (`language/library.md`, Roles; `language/values.md`, Literals and
/// Operators): a number of a system, the `List`, the `Array`, an address,
/// a sort, or nothing a form reads. The one read every form chosen by the
/// role of the head of its type expected makes
/// (`luminus_elaboration`, `features/roles.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Played {
    Number(crate::number_values::NumberType),
    List,
    Array,
    Address,
    Sort,
    Other,
}

/// What the head of `type_` plays, read at its weak head where `at`
/// stands. A head that is a hole waits on it.
#[waits]
pub fn played_at<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Played, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let head = crate::features::weak_head(at, type_, world).await?;
    played_by(here, head).await
}

/// What the head of `type_` plays, read where `at` stands with each hole
/// at its head read through and nothing else opened: no definition
/// unfolded and no call computed (`Reader::holes_read`). So a type whose
/// head is a definition plays nothing here, whatever it unfolds to, as
/// Rocq reads the class of a coercion's type (`find_class_type`,
/// `whd_betaiotazeta`). A head that is a hole waits on it.
#[waits]
pub fn played_unopened_at<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Played, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let head = here
        .reader()
        .holes_read(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    played_by(here, head).await
}

/// What `head`, a type read at its head, plays.
#[waits]
fn played_by<'w, 'b, Read: 'static>(
    here: crate::features::Here<'w, 'b>,
    head: crate::values::AtItsHead<Read>,
) -> Result<Played, Refusal> {
    use crate::number_values::NumberType;
    use luminus_terms::{Known, Table};
    let world = here.world;
    if let Node::Sort { .. } = world.store.node(head) {
        return Ok(Played::Sort);
    }
    let reader = here.reader();
    let number = reader
        .number_type(head)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if number != NumberType::Other {
        return Ok(Played::Number(number));
    }
    let known = reader
        .applied(head)
        .and_then(|(global, ..)| reader.known(global));
    Ok(match known {
        Some(Known::List) => Played::List,
        Some(Known::Former {
            table: Some(Table::Array),
            ..
        }) => Played::Array,
        Some(Known::Former {
            table: Some(Table::Address),
            ..
        }) => Played::Address,
        _ => Played::Other,
    })
}

/// A callee's type read as a function type, as the entries of its call
/// read it (`luminus_elaboration`, `features/entries.rs`): its kind, and its
/// binders as written.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct CalleeType {
    pub kind: crate::values::FunctionKind,
    /// The function type, read.
    value: WeakHead,
}

/// `type_`, the type of a callee, read as a type where `at` stands: none
/// where it is no function type. A head that is a hole waits on it.
#[waits]
pub fn callee_type<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Option<CalleeType>, Refusal> {
    let read = crate::features::read_type(at, type_, world).await?;
    Ok(match world.store.node(read) {
        Node::FunctionType { kind, .. } => Some(CalleeType { kind, value: read }),
        _ => None,
    })
}

/// The kind `kind` of a function type stands for where `at` stands
/// (`Reader::kind`).
#[waits]
pub fn kind_of<'w, 'b>(
    at: Asked,
    kind: crate::values::FunctionKind,
    world: &'w World<'b>,
) -> Result<luminus_terms::Kind, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let kind = here.reader().kind(kind).await;
    kind.map_err(|wrong| here.refuse(wrong))
}

/// The value of the default `= e` of the binder of `callee` after
/// `before`, the values of the binders before it, where `at` stands; none
/// where the binder writes no term for its default.
#[waits]
pub fn callee_default<'w, 'b>(
    at: Asked,
    (callee, before): (CalleeBinders, luminus_rules::Array<crate::values::Value>),
    world: &'w World<'b>,
) -> Result<Option<crate::values::Value>, Refusal> {
    let closure = callee.closure(world);
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let default = here
        .reader()
        .binder_default(closure, before.read(world))
        .await;
    default.map_err(|wrong| here.refuse(wrong))
}

/// Whether `callee`, the type of a constructor or a tuple type, builds a
/// value of a type of class `ghost` at its declaration
/// (`language/syntax.md`, Application): a constructor's result read under
/// its binders, each a new variable, so a type parameter counts as
/// `linear`; a tuple type itself, where `at` stands.
#[waits]
pub fn builds_erased<'w, 'b>(
    at: Asked,
    callee: CalleeBinders,
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    use crate::features::properties::{
        Property,
        class::{Answer, TypeClass},
    };
    let (built, context) = match world.store.node(callee.value) {
        Node::FunctionType { closure, .. } => {
            let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
            let reader = here.reader();
            let mut context = crate::world::Context::EMPTY;
            let mut variables = luminus_rules::Array::new();
            for _ in 0..reader.binders(closure) {
                let type_ = reader.binder_type(closure, variables.read(world)).await;
                let type_ = type_.map_err(|wrong| here.refuse(wrong))?;
                let variable = world.store.variable(world.depth(context));
                variables = variables.with(variable, world);
                context = world.bind(context, type_, None);
            }
            let result = reader.result(closure, variables.read(world)).await;
            (result.map_err(|wrong| here.refuse(wrong))?, context)
        }
        _ => (callee.value.value(), at.context),
    };
    let class = crate::features::property_at(at, (Property::Class, built, context), world).await?;
    let class = TypeClass::of_word(class);
    Ok(class.in_program == Answer::No && class.used_once == Answer::No)
}

impl CalleeType {
    /// The binders of the function type.
    pub fn binders(self) -> CalleeBinders {
        CalleeBinders { value: self.value }
    }
}

/// The binders the entries written after a callee fill
/// (`language/syntax.md`, Application): of the function type of a function
/// or a constructor, or of a tuple type, whose tuples take their entries
/// as a call does. A function type or a tuple type, read.
#[derive(Clone, Copy, Debug, luminus_rules::Identity, ContentOrder)]
pub struct CalleeBinders {
    value: WeakHead,
}

impl CalleeBinders {
    /// The binders of `value`, a function type or a tuple type.
    pub(crate) fn of(value: WeakHead) -> CalleeBinders {
        CalleeBinders { value }
    }

    /// What the binders are read under.
    pub(crate) fn closure(self, world: &World<'_>) -> crate::values::Closure {
        match world.store.node(self.value) {
            Node::FunctionType { closure, .. } | Node::TupleType(closure) => closure,
            _ => unreachable!("a callee's binders are of a function type or a tuple type"),
        }
    }

    /// The binders, as written, in their order, with the text of each
    /// one's name.
    pub fn each<'w>(
        self,
        world: &'w World<'_>,
    ) -> impl Iterator<Item = (luminus_terms::Binder, Option<&'w str>)> + 'w {
        let closure = self.closure(world);
        let block = world.source(closure.source);
        let binders = match block.form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::TupleType { binders } => binders,
            _ => unreachable!("a callee's binders are read off its closure"),
        };
        (0..binders.len()).map(move |index| {
            let binder = binders.get(index);
            (binder, binder.name.map(|name| block.text(name)))
        })
    }

    /// Whether each binder, in their order, is declared a type: its type
    /// is written a sort (`language/syntax.md`, Some value of a type).
    pub fn declared_types<'w>(self, world: &'w World<'_>) -> impl Iterator<Item = bool> + 'w {
        let block = world.source(self.closure(world).source);
        self.each(world).map(move |(binder, _)| {
            matches!(block.form(binder.type_), luminus_terms::Form::Sort(..))
        })
    }
}

impl CalleeBinders {
    /// Whether each binder, in their order, is written `Content` of a type
    /// (`language/memory.md`, Cells): a value of that type given there is
    /// its `.Initialized`, which the elaborator writes. Read off the type
    /// as written, by the name of the language its head is stated to be,
    /// so nothing waits.
    pub fn contents<'w>(self, world: &'w World<'_>) -> impl Iterator<Item = bool> + 'w {
        let source = self.closure(world).source;
        self.each(world).map(move |(binder, _)| {
            world.known_applied(source, binder.type_) == Some(luminus_terms::Known::Content)
        })
    }
}

impl World<'_> {
    /// The name of the language the head of `term`, a term of `source`
    /// written as a mention applied to one value, is stated to be.
    fn known_applied(
        &self,
        source: crate::values::Source,
        term: luminus_terms::Term,
    ) -> Option<luminus_terms::Known> {
        let block = self.source(source);
        let luminus_terms::Form::Application {
            function,
            arguments,
        } = block.form(term)
        else {
            return None;
        };
        let luminus_terms::Form::Mention(target, _) = block.form(function) else {
            return None;
        };
        if arguments.len() != 1 {
            return None;
        }
        match target {
            luminus_terms::Target::Own(member) => self.source(source.members()).known(member),
            luminus_terms::Target::Imported(import) => {
                let (imported, member) = block.imported(import);
                self.source(self.store.source(imported)).known(member)
            }
        }
    }
}

impl World<'_> {
    /// The number of the constructor `member` among the constructors of
    /// its `type`, `former`, in the order a `match` numbers its branches.
    pub fn constructor_number(
        &self,
        former: crate::values::Global,
        member: luminus_terms::Member,
    ) -> Option<u32> {
        let constructors = self.source(former.source).constructors(former.member);
        Some(constructors.iter().position(|&each| each == member)? as u32)
    }

    /// `member` of `block`, a block the run admitted, as a value names it.
    pub fn imported_global(
        &self,
        block: &std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
    ) -> crate::values::Global {
        crate::values::Global {
            source: self.store.source(block),
            member,
        }
    }

    /// The block a source of another block reads, where it is one.
    pub fn imported_block(
        &self,
        source: crate::values::Source,
    ) -> Option<&std::sync::Arc<luminus_terms::Block>> {
        match source {
            crate::values::Source::Imported(held) => Some(self.store.held(held)),
            _ => None,
        }
    }
}
