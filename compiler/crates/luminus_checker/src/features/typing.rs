//! The rules every form has: a form no feature answers is refused with
//! what it is, and a form with no rule of its own for `Check` is checked
//! by inferring its type and fitting it where the type asked is. A type
//! given for a marked sort belongs to it by its class (`properties`).

use luminus_rules::{Refusal, ask, require, waits};

use crate::World;
use crate::convert::Comparison;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::properties::Fit;
use crate::features::{evaluated, weak_head};
use crate::questions::{Check, Infer};
use crate::values::Node;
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
        &[],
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
        require(
            world.fits(asked, type_, asked.context, Fit::Sort(sort)),
            &[],
            (),
        )
        .await;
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

/// That two solutions of one hole are one (`luminus_rules::Equation`):
/// two terms at one scope, read there, are the same value; two kinds are
/// one kind. Two scopes apart, or a term and a kind, refuse.
#[waits]
pub fn same_solutions<'w, 'b>(
    (first, second): (crate::holes::Solved, crate::holes::Solved),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    use crate::holes::Solution;
    let apart = || world.block_fault(None, Wrong::Malformed);
    match (world.solution(first), world.solution(second)) {
        (Solution::Kind(one), Solution::Kind(other)) if one == other => Ok(()),
        (Solution::Scoped(one, scope), Solution::Scoped(other, other_scope))
            if scope == other_scope =>
        {
            let at = world.asked_at(scope, one);
            let one = value_at(at, one, world).await?;
            let other = value_at(at, other, world).await?;
            require(
                world.converts(at, (at.context, one, other, Comparison::Same)),
                &[],
                (),
            )
            .await;
            Ok(())
        }
        _ => Err(apart()),
    }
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
    let Some(trait_) = type_former(at, type_, world).await? else {
        return Ok(None);
    };
    let head = crate::features::weak_head(at, type_, world).await?;
    let Some(argument) = reader
        .applied(head.value())
        .and_then(|(_, _, arguments)| arguments.first().copied())
    else {
        return Ok(None);
    };
    Ok(type_former(at, argument, world)
        .await?
        .map(|former| (trait_, former, type_)))
}

/// What `type_` is to a number written at it, read at its weak head where
/// `at` stands (`number_values.rs`, `number_type`): the one reading the
/// checker's rule of a number and the elaborator's form of one share. A
/// head that is a hole waits on it.
#[waits]
pub fn number_type_at<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<crate::number_values::NumberType, Refusal> {
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let head = crate::features::weak_head(at, type_, world).await?;
    here.reader()
        .number_type(head.value())
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// What a type is to a proposition that compares two of its values
/// (`language/values.md`, Operators, Propositions): two numbers meet by
/// their systems, two floats are compared by IEEE 754's `Same`, two
/// addresses by the equality of their addresses, and any other two by
/// `Equal`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Compared {
    Number(crate::number_values::NumberType),
    Float,
    Address,
    Other,
}

/// What `type_` is to a proposition that compares two of its values, read
/// at its weak head where `at` stands. A head that is a hole waits on it.
#[waits]
pub fn compared_at<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Compared, Refusal> {
    use crate::number_values::NumberType;
    let here = crate::features::Here::new(world, at).in_run(luminus_rules::region().await);
    let head = crate::features::weak_head(at, type_, world).await?;
    let reader = here.reader();
    let number = reader
        .number_type(head.value())
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(match number {
        NumberType::Float => Compared::Float,
        NumberType::Other => match reader.applied(head.value()) {
            Some((global, ..))
                if matches!(
                    reader.known(global),
                    Some(luminus_terms::Known::Former {
                        table: Some(luminus_terms::Table::Address),
                        ..
                    })
                ) =>
            {
                Compared::Address
            }
            _ => Compared::Other,
        },
        number => Compared::Number(number),
    })
}

/// Whether `type_`, read at its weak head where `at` stands, is a sort. A
/// head that is a hole waits on it.
#[waits]
pub fn is_sort_at<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let head = crate::features::weak_head(at, type_, world).await?;
    Ok(matches!(world.store.node(head), Node::Sort { .. }))
}

/// A callee's type read as a function type, as the entries of its call
/// read it (`luminus_elaboration`, `forms/entries.rs`): its kind, and its
/// binders as written.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct CalleeType {
    pub kind: crate::values::FunctionKind,
    /// The function type, read.
    value: crate::values::Value,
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
    Ok(match world.store.node_as_it_stands(read) {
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
    let (built, context) = match world.store.node_as_it_stands(callee.value) {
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
        _ => (callee.value, at.context),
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
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct CalleeBinders {
    value: crate::values::Value,
}

impl CalleeBinders {
    /// The binders of `value`, a function type or a tuple type.
    pub(crate) fn of(value: crate::values::Value) -> CalleeBinders {
        CalleeBinders { value }
    }

    /// What the binders are read under.
    pub(crate) fn closure(self, world: &World<'_>) -> crate::values::Closure {
        match world.store.node_as_it_stands(self.value) {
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
