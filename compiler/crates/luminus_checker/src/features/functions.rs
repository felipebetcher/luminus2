//! Functions (`language/syntax.md`, Functions): function types, functions
//! and calls.
//!
//! A function type is a type where each binder is one and so is its
//! result, under the binders, and a binder's mark fits the class of its
//! type (`properties`); it stands at the `max` of their levels. Where its
//! kind waits on a hole, no mark was written, and the elaborator writes
//! the kind the language gives it (`language/theory.md`, Three kinds of
//! function); the rule reads it only once told, and `kind_read` says what
//! the classes are that the language's rule reads. A
//! function is checked against a function type of its kind, binder for
//! binder, and its body against the result. A default stands where its
//! binder does not run (`language/syntax.md`, Defaults). A call gives each binder an
//! argument of its type, read under the arguments before it, a type that
//! takes the binder's mark (read again at each instance), and has the
//! result's type at the arguments. What may not end is given to no
//! erased binder, and stands in no function that is erased or tracked
//! (`termination/`). A function closes its binders and counts its body
//! as its result, and a call counts each argument at its binder
//! (`uses.rs`). A call of the cycle in work carries what it hands on to
//! instance binders (`termination/instances.rs`). What a call runs, and
//! whether it is a term, is rule 6 (`actions.rs`); which parameters are
//! variables of the program to it is read off the function type here
//! (`parameters`).
//!
//! **Keys** (`constants.rs` states the rule): a key of a function type
//! names no binder before it that runs (`Running`); a function's binder
//! is a key where its type's is, and it, a binder chosen at compile time
//! and a function the checker runs stand only on the whole value of a
//! definition or on a join point (`function_binder`, `function_kind`).
//! The argument of a key at a compiled call, and a call of a function the
//! checker runs, are asked to be computed (`Computed`); the argument of a
//! join point's key is not given on a path the checker does not decide
//! (`decided_since`). A call of the member stated `outer` has the type
//! memory answers (`OuterResult`).

use crate::evaluate::Reader;
use crate::features::memory::OuterResult;
use crate::member_facts::whole_declaration_of;
use luminus_rules::{Array, Feature, Refusal, ask, indices, region, require, waits};
use luminus_terms::Term;
use luminus_terms::{Binders, Class, Declaration, Default, Form, Kind, Kinded, SequenceStatement};

use crate::World;
use crate::compile_time::chosen_type;
use crate::computation::{calls_through, parameters_named};
use crate::convert::Comparison;
use crate::features::answers::{
    At, Binder, BinderList, Body, Builds, Call, Event, Hold, Parts, Role, Stands, answer, event,
    hold_of, place,
};
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::properties::{Fit, Property};
use crate::features::{Here, evaluated, never_built, read_type, sort_level};
use crate::propositions::erased_binder;
use crate::questions::{Check, Infer};
use crate::values::{Closure, FunctionKind, Head, Level, Node, Source, Spine, Value};
use crate::world::{Asked, Bound, Context, Standing, Typed, Variable, Wrong};

pub struct Functions;
impl Feature for Functions {}

#[waits]
pub(crate) fn infer_function_type<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::FunctionType {
        kind,
        binders,
        result,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let mut defaulted: Array<Defaulted> = Array::new();
    let mut levels: Array<Level> = Array::new();
    // The binders a key's type may not name (`constants.rs`).
    let keyed = (0..binders.len()).any(|index| binders.get(index).constant);
    let mut running = Running::default();
    let mut context = asked.context;
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        let typed = {
            let part_question = world.infer(here.erased(binder.type_, context));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let (level, type_) = here
            .type_written(type_type, (context, binder.type_))
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        levels = levels.with(level, world);
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            require(world.fits(at, type_, context, Fit::Mark(mark)), &[], ()).await;
        }
        if keyed && binder.constant {
            running.key(here, (binders, index))?;
            running.note(world, false);
        } else if keyed {
            let reader = here.reader_in(context);
            let chosen = chosen_type(reader, type_)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
            // Of a declaration of a `type` that lacks constructors, no
            // binder is read to run, which refuses nothing: the block's end
            // asks the declaration again where the block is whole.
            let mut runs = !chosen;
            if runs {
                runs = match world.judged_at(asked.clock) {
                    Some(clock) => {
                        let class = world.property(Property::Class, type_, context, clock);
                        let class = TypeClass::of_word(ask(class).await?.0);
                        class.marked(binder.mark) != TypeClass::GHOST
                    }
                    None => false,
                };
            }
            running.note(world, runs);
        }
        if binder.default != Default::Written && !binder.constant {
            let at = here.part(binder.type_, context, None);
            let given = matches!(binder.default, Default::Given(_));
            defaulted = defaulted.with((index, at, binder.mark, type_, given), world);
        }
        if let Default::Given(default) = binder.default {
            let typed = {
                let part_question = world.check(Asked {
                    expected: Some(type_),
                    ..here.erased(default, context)
                });
                let answered = ask(part_question).await?;
                parts.part(part_question, answered)
            };
            parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        }
        context = world.bind(context, type_, None);
    }
    let typed = {
        let part_question = world.infer(here.erased(result, context));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let type_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let level = sort_level(asked, type_type, world).await?;
    levels = levels.with(level, world);
    if !defaulted.is_empty() {
        let result = evaluated(asked, (context, result), world).await?;
        defaults_stand(asked, (defaulted, kind, result, context), world).await?;
    }
    let store = &world.store;
    let sort = store.value(Node::Sort {
        class: None,
        level: world.max(levels.read(world)),
    });
    answer(asked, (parts, sort), world).await
}

/// What the language's rule of the kind of a function type that writes no
/// mark reads (`language/theory.md`, Three kinds of function), each class
/// read where the block is whole. The rule is the elaborator's: it writes
/// the kind, and this read says only what the classes are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KindRead {
    /// The result is a type.
    ResultIsAType,
    Classes {
        /// A binder is marked `tracked`, or declared of a type known to be
        /// used once.
        binder_used_once: bool,
        /// The result is of class `ghost`.
        result_ghost: bool,
    },
}

/// The kind of a function type that writes no mark, nobody's to decide in
/// an attempt: a site of the block, which the term names as a name of the
/// engine (`Kinded::Waits` of a cell that is no hole), asked by whoever
/// needs the kind (`Reader::kind`). The elaborator answers it by the language's rule from
/// the classes it reads (`kind_read`); the class of a `type` whose field
/// the function type is reads it again, so the two are a cycle of
/// questions, and each assumes the least of itself: the rounds settle at
/// the least kind that agrees with the classes, as the kernel's
/// `kinds_owed` does (`../proof/search/`, the holes' programs K1, K2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KindAt(pub luminus_rules::Cell);

impl luminus_rules::Value for KindAt {
    fn id(self) -> luminus_rules::ValueId {
        self.0.id()
    }
    fn of(id: luminus_rules::ValueId) -> KindAt {
        KindAt(luminus_rules::Cell::of(id))
    }
}

/// A kind, as an answer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FoundKind(pub Kind);

impl luminus_rules::Value for FoundKind {
    fn id(self) -> luminus_rules::ValueId {
        let code: u32 = match self.0 {
            Kind::Runs => 0,
            Kind::Erased => 1,
            Kind::Tracked => 2,
            Kind::Checked => 3,
        };
        code.id()
    }
    fn of(id: luminus_rules::ValueId) -> FoundKind {
        FoundKind(match u32::of(id) {
            0 => Kind::Runs,
            1 => Kind::Erased,
            2 => Kind::Tracked,
            _ => Kind::Checked,
        })
    }
}

impl luminus_rules::Question for KindAt {
    type Answer = FoundKind;
    type Owner = crate::Typing;
    /// Erased below runs: a round moves its answer up, from the least.
    fn join(self, first: FoundKind, second: FoundKind) -> Option<FoundKind> {
        match (first.0, second.0) {
            (one, other) if one == other => Some(first),
            (Kind::Erased, Kind::Runs) | (Kind::Runs, Kind::Erased) => Some(FoundKind(Kind::Runs)),
            _ => None,
        }
    }
    fn assumption(self) -> Option<FoundKind> {
        Some(FoundKind(Kind::Erased))
    }
}

/// What the kind of the function type `asked` asks of reads (`KindRead`).
#[waits]
pub fn kind_read<'w, 'b>(asked: Asked, world: &'w World<'b>) -> Result<KindRead, Refusal> {
    let Form::FunctionType {
        binders, result, ..
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(Here::new(world, asked).refuse(Wrong::Malformed));
    };
    let clock = crate::world::Clock::kind_found();
    let mut context = asked.context;
    let mut binder_used_once = false;
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        let type_ = evaluated(asked, (context, binder.type_), world).await?;
        if !binder_used_once {
            binder_used_once = binder.mark == Some(Class::Tracked) || {
                let class = world.property(Property::Class, type_, context, clock);
                let class = TypeClass::of_word(ask(class).await?.0);
                class.marked(binder.mark).known_used_once()
            };
        }
        context = world.bind(context, type_, None);
    }
    let result = evaluated(asked, (context, result), world).await?;
    let result = crate::features::weak_head(asked, result, world).await?;
    if let Node::Sort { .. } = world.store.node(result) {
        return Ok(KindRead::ResultIsAType);
    }
    let class = world.property(Property::Class, result, context, clock);
    let class = TypeClass::of_word(ask(class).await?.0);
    Ok(KindRead::Classes {
        binder_used_once,
        result_ghost: class.in_program == Answer::No && class.used_once == Answer::No,
    })
}

/// A binder that writes a default and is no key: its position, where it
/// stands, its mark, its type, and whether it gives the default.
type Defaulted = (usize, Asked, Option<luminus_terms::Class>, Value, bool);

/// Whether each default of a function type stands (`language/syntax.md`,
/// Defaults): on a binder that does not run, a key or any binder of an
/// erased callee, and on a token only `= _`. The binders of a
/// constructor's type are its former's, whose defaults are those of an
/// erased callee, then its fields, which run where a value of the type
/// it builds does: a default on a field of a type held `ghost` stands.
/// `defaulted` holds, of each binder with a default, where it stands,
/// its mark, its type and whether it gives the default; `result` is the
/// result of the function type, read in `context`; `kind` its kind as
/// written, which, where it waits on a hole, is read once told.
#[waits]
fn defaults_stand<'w, 'b>(
    asked: Asked,
    (defaulted, kind, result, context): (
        Array<Defaulted>,
        Kinded<luminus_rules::Cell>,
        Value,
        Context,
    ),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    // Of a declaration of a `type` that lacks constructors, judged where
    // the block is whole, at its end: a constructor's fields run as the
    // class of its own `type` says.
    if world.judged_at(asked.clock).is_none() {
        return Ok(());
    }
    // The defaults on a constructor's parameters are its former's.
    let parameters = match asked.whole_is() {
        Some(crate::world::WholeIs::ConstructorType { parameters }) => Some(parameters as usize),
        _ => None,
    };
    let fields_run = match parameters {
        Some(_) => {
            hold_of(asked, (result, context, None, Standing::Runs), world).await? != Hold::Ghost
        }
        None => kind_told(asked, kind, world).await? != Kind::Erased,
    };
    for position in indices(0..defaulted.len()) {
        let (index, at, mark, type_, given) = defaulted.read(world)[position];
        if !fields_run || parameters.is_some_and(|parameters| index < parameters) {
            continue;
        }
        let refused = match hold_of(at, (type_, at.context, mark, Standing::Runs), world).await? {
            Hold::Free | Hold::Linear => true,
            Hold::Tracked => given,
            Hold::Ghost => false,
        };
        if refused {
            return Err(world.fault(at, Wrong::DefaultWhereItRuns));
        }
    }
    Ok(())
}

/// The kind of the function type `asked` asks of, written `kind`: as
/// written, or, where it waits on a hole, as the hole is told.
#[waits]
fn kind_told<'w, 'b>(
    asked: Asked,
    kind: Kinded<luminus_rules::Cell>,
    world: &'w World<'b>,
) -> Result<Kind, Refusal> {
    if let Kinded::Is(kind) = kind {
        return Ok(kind);
    }
    let value = evaluated(asked, (asked.context, asked.term), world).await?;
    let value = crate::features::weak_head(asked, value, world).await?;
    match world.store.node(value) {
        Node::FunctionType { kind, .. } => {
            crate::features::typing::kind_of(asked, kind, world).await
        }
        _ => Err(Here::new(world, asked).refuse(Wrong::Malformed)),
    }
}

#[waits]
pub(crate) fn check_function<'w, 'b>(
    question: Check,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let expected = asked.expected.expect("a question to check names a type");
    let Form::Function {
        kind,
        binders,
        body,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let expected_head = read_type(asked, expected, world).await?;
    let Node::FunctionType {
        kind: expected_function_kind,
        closure,
    } = world.store.node(expected_head)
    else {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    };
    let reader = here.reader();
    let expected_kind = reader
        .kind(expected_function_kind)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    match kind {
        Kinded::Is(kind) if kind != expected_kind => {
            return Err(here.refuse(Wrong::Mismatch {
                found: None,
                expected,
            }));
        }
        Kinded::Is(_) => {}
        // A function whose kind is at a site of the block has the kind
        // the block gives the site.
        Kinded::Waits(site) if !site.is_hole() => {
            let found = reader.kind(FunctionKind::Site(site)).await;
            if found.map_err(|wrong| here.refuse(wrong))? != expected_kind {
                return Err(here.refuse(Wrong::Mismatch {
                    found: None,
                    expected,
                }));
            }
        }
        // A function that writes no kind mark has the kind of the type
        // expected (`language/theory.md`, Three kinds of function).
        Kinded::Waits(_) => {
            let waits = evaluated(asked, (asked.context, asked.term), world).await?;
            let Node::Waits {
                head: Head::KindHole { closure, .. },
                ..
            } = world.store.node(waits)
            else {
                return Err(here.refuse(Wrong::Malformed));
            };
            let found = world.store.value(Node::Function {
                kind: expected_function_kind,
                closure,
            });
            require(
                world.converts(asked, (asked.context, waits, found, Comparison::Same)),
                &[],
                (),
            )
            .await;
        }
    }
    if reader.binders(closure) != binders.len() {
        return Err(here.refuse(Wrong::Mismatch {
            found: None,
            expected,
        }));
    }
    let bounds = Array::of(parameters(world, closure), world);
    let of_member = asked.context == crate::world::Context::EMPTY && asked.is_whole_body();
    function_kind(here, expected_kind, of_member)?;
    // A join point is code of the definition around it, compiled in its
    // copies: its keys are that definition's (`constants.rs`).
    let joins = of_join(world, asked);
    // Where the body stands: an erased function counts nothing, and the
    // body of a tracked one is tracked (`uses.rs`).
    let standing = match (asked.standing, expected_kind) {
        (Standing::Erased, _) | (_, Kind::Erased | Kind::Checked) => Standing::Erased,
        (_, Kind::Tracked) => Standing::Tracked,
        (_, Kind::Runs) => Standing::Runs,
    };
    let mut parts = Parts::default();
    let mut context = asked.context;
    let mut variables: Array<Value> = Array::new();
    let mut bound = Array::new();
    let mut ended = false;
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        let typed = {
            let part_question = world.infer(here.erased(binder.type_, context));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        // The binder's type is the type asked's there: said before anything
        // reads the binder's type, which waits on a hole only this decides
        // where the elaborator left the type to it.
        let depth = world.depth(context);
        {
            let written = here
                .evaluate(context, binder.type_)
                .await
                .map_err(|wrong| here.refuse(wrong))?;
            let asked_type = reader
                .binder_type(closure, variables.read(world))
                .await
                .map_err(|wrong| here.refuse(wrong))?;
            require(
                world.converts(asked, (context, written, asked_type, Comparison::Same)),
                &[],
                (),
            )
            .await;
        }
        let asked_key = type_binder(world, closure, index).is_some_and(|asked| asked.constant);
        let whole = of_member || joins;
        let (type_, closed) = binder_checked(
            here,
            (type_type, context, binder.type_),
            (binder.constant, asked_key),
            (expected_kind, whole),
        )
        .await?;
        if let Some(mark) = binder.mark {
            let at = here.part(binder.type_, context, None);
            require(world.fits(at, type_, context, Fit::Mark(mark)), &[], ()).await;
        }
        let asked_mark = world.binder_mark(closure, index);
        if binder.mark != asked_mark {
            let at = here.part(binder.type_, context, None);
            let alike = Fit::Alike(binder.mark, asked_mark);
            require(world.fits(at, type_, context, alike), &[], ()).await;
        }
        let hold = match standing {
            Standing::Erased => Hold::Ghost,
            _ => hold_of(here.asked, (type_, context, binder.mark, standing), world).await?,
        };
        // A binder in the program holds nothing chosen at compile time
        // (`properties/chooses.rs`).
        if standing == Standing::Runs && hold != Hold::Ghost && !closed {
            let at = here.part(binder.type_, context, None);
            require(world.fits(at, type_, context, Fit::InProgram), &[], ()).await;
        }
        // A binder of a type no value of which can be built ends every
        // path of the body.
        let ends = !ended
            && standing != Standing::Erased
            && never_built(here.asked, (type_, context), world).await?;
        ended |= ends;
        variables = variables.with(world.store.variable(depth), world);
        let variable = Variable {
            bound: match (
                closed,
                bounds.read(world).get(index).copied().unwrap_or(false),
            ) {
                (true, _) => Bound::Constant,
                (false, true) => Bound::Program,
                (false, false) => Bound::Closed,
            },
            ..Variable::CLOSED
        };
        context = world.with_mark(
            world.bind_variable(context, (type_, None), variable),
            binder.mark,
        );
        let binder = Binder {
            level: depth,
            hold,
            type_,
            context,
            site: binder.type_,
            ends,
        };
        bound = bound.with(binder, world);
    }
    let result = reader
        .result(closure, variables.read(world))
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if standing == Standing::Runs && expected_kind == Kind::Runs {
        require(
            world.fits(here.asked, result, context, Fit::InProgram),
            &[],
            (),
        )
        .await;
    }
    let bound = BinderList::of(world, bound.read(world));
    let mut parts = event(asked, (parts, Event::Binds(bound)), world).await?;
    let typed = {
        let part_question = world.check(Asked {
            standing,
            ..here.part(body, context, Some(result))
        });
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let body = Body {
        kind: expected_kind,
        result,
        context,
        standing,
        outer: world.depth(asked.context),
        of_member,
        join: joins,
    };
    let parts = place(asked, (parts, typed, Stands::Body(body)), world).await?;
    let parts = event(asked, (parts, Event::Close), world).await?;
    answer(asked, (parts, expected), world).await
}

/// Whether the function `asked` checks is that of the join point its
/// context binds last.
fn of_join(world: &World<'_>, asked: Asked) -> bool {
    let store = &world.store;
    let Some(value) = store.lookup(world.environment(asked.context), 0) else {
        return false;
    };
    let Node::Waits {
        head: Head::Join(statement),
        spine: Spine::NONE,
    } = store.node(value)
    else {
        return false;
    };
    let closure = store.statement_closure(statement).closure;
    if closure.source.members() != Source::Work {
        return false;
    }
    let Form::Sequence { statements, .. } = world.source(closure.source).form(closure.term) else {
        return false;
    };
    let cursor = store.statement_closure(statement).cursor;
    matches!(
        statements.read(statements.at(cursor)),
        Some((SequenceStatement::Join { value, .. }, _)) if value == asked.term
    )
}

#[waits]
pub(crate) fn infer_application<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Application {
        function,
        arguments,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    // A join point's name is no value: its type is read only here.
    let mut parts = Parts::default();
    let (function_type, join) = match world.join_point(asked.context, (asked.source, function)) {
        Some(type_) => (type_, true),
        None => {
            let typed = {
                let part_question = world.infer(here.part(function, asked.context, None));
                let answered = ask(part_question).await?;
                parts.part(part_question, answered)
            };
            let type_ = typed.type_(world);
            parts = place(asked, (parts, typed, Stands::Callee), world).await?;
            (type_, false)
        }
    };
    let builds = builds(here, function, world).await?;
    // The level of the name of the join point called.
    let join_level = match (join, world.source(asked.source).form(function)) {
        (true, Form::Variable(index)) => Some(world.depth(asked.context) - 1 - index),
        _ => None,
    };
    let function_type = read_type(asked, function_type, world).await?;
    let Node::FunctionType { kind, closure } = world.store.node(function_type) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    let kind = reader
        .kind(kind)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if reader.binders(closure) != arguments.len() {
        return Err(here.refuse(Wrong::Malformed));
    }
    // How the binders of a tracked function hold what they are given.
    let held_where = match (kind, asked.standing) {
        (Kind::Tracked, _) | (_, Standing::Tracked) => Standing::Tracked,
        _ => Standing::Runs,
    };
    let mut values: Array<Value> = Array::new();
    for index in indices(0..arguments.len()) {
        let argument = arguments.get(index);
        // An argument of a type former, of a constructor's parameter, of
        // an erased function or for an erased binder is erased.
        let mark = world.binder_mark(closure, index);
        let key = binder_key(world, closure, index);
        let role = builds.role(index as u32);
        // Whether the binder is read as erased: where a call of a function
        // the checker runs computes it, or nothing before says it is.
        let read = (asked.standing == Standing::Runs && kind == Kind::Checked)
            || !(here.uncounted()
                || key
                || matches!(kind, Kind::Erased | Kind::Checked)
                || matches!(role, Role::Former | Role::Parameter));
        let (type_, erased_by_binder) =
            argument_binder((here, reader), (closure, values), (read, mark))
                .await
                .map_err(|wrong| here.refuse(wrong))?;
        // A mark is read again at each instance of the binder's type.
        if let Some(mark) = mark {
            let at = here.part(argument, asked.context, None);
            let fit = Fit::Instance(mark);
            require(world.fits(at, type_, asked.context, fit), &[], ()).await;
        }
        // The checker computes the argument of a key at a call that is
        // compiled, and each argument of a call of a function it runs
        // (`constants.rs`).
        let computes = asked.standing == Standing::Runs
            && match kind {
                Kind::Runs => key,
                Kind::Checked => !erased_by_binder,
                Kind::Erased | Kind::Tracked => false,
            };
        if computes {
            let part = here.part(argument, asked.context, Some(type_));
            ask(world.computed(part)).await?;
            if key && let Some(level) = join_level {
                decided_since(here, level)?;
            }
        }
        let erased = here.uncounted()
            || key
            || matches!(kind, Kind::Erased | Kind::Checked)
            || matches!(role, Role::Former | Role::Parameter)
            || erased_by_binder
            // A binder that holds its value `ghost` by its class, as one
            // of a `ghost type` (`language/theory.md`, Counting).
            || (asked.standing != Standing::Erased
                && hold_of(here.asked, (type_, asked.context, mark, held_where), world).await?
                    == Hold::Ghost);
        let standing = match erased {
            true => Standing::Erased,
            false => asked.standing,
        };
        let typed = {
            let part_question = world.check(Asked {
                standing,
                ..here.part(argument, asked.context, Some(type_))
            });
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let at = At {
            type_,
            mark,
            standing: held_where,
        };
        let stands = Stands::Argument {
            term: argument,
            at,
            role,
        };
        parts = place(asked, (parts, typed, stands), world).await?;
        let value = evaluated(asked, (asked.context, argument), world).await?;
        values = values.with(value, world);
    }
    let (value, outer, result) = call_result((here, reader), (join, function), (closure, values))
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let result = match (outer, result) {
        (Some(question), _) => ask(question).await?.0,
        (None, Some(result)) => result,
        (None, None) => return Err(here.refuse(Wrong::Malformed)),
    };
    let call = Call {
        function,
        value,
        type_: function_type,
        kind,
        join: match (join, world.source(asked.source).form(function)) {
            (true, Form::Variable(index)) => Some(index),
            _ => None,
        },
        builds,
        values: world.store.values(values.read(world)),
        result,
    };
    let parts = event(asked, (parts, Event::Call(call)), world).await?;
    answer(asked, (parts, result), world).await
}

/// A call checked where a type is asked: the fit of its result, read
/// from its arguments as they are written, is required before its
/// arguments are checked, then the call is checked by its type
/// (`typing.rs`). A rule says what it knows before it waits: a hole among
/// the arguments may wait on a type only that fit tells.
#[waits]
pub(crate) fn check_application<'w, 'b>(
    question: Check,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    if let (Some(result), Some(expected)) =
        (application_result(asked, world).await?, asked.expected)
    {
        let fits = (asked.context, result, expected, Comparison::Fits);
        require(world.converts(asked, fits), &[], ()).await;
    }
    crate::features::typing::check_by_type(question, world).await
}

/// The type of the result of the call `asked` asks of, read from its
/// arguments as they are written, none of them checked: none for the call
/// of a join point, or one whose result memory gives (`OuterResult`), or
/// where the callee's type is not read as a function type of as many
/// binders; the check by type says what is wrong there.
#[waits]
fn application_result<'w, 'b>(
    asked: Asked,
    world: &'w World<'b>,
) -> Result<Option<Value>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Application {
        function,
        arguments,
    } = world.source(asked.source).form(asked.term)
    else {
        return Ok(None);
    };
    if world
        .join_point(asked.context, (asked.source, function))
        .is_some()
    {
        return Ok(None);
    }
    let Ok(typed) = ask(world.infer(here.part(function, asked.context, None))).await else {
        return Ok(None);
    };
    let Ok(function_type) = read_type(asked, world.type_found(typed), world).await else {
        return Ok(None);
    };
    let Node::FunctionType { closure, .. } = world.store.node(function_type) else {
        return Ok(None);
    };
    let reader = here.reader();
    if reader.binders(closure) != arguments.len() {
        return Ok(None);
    }
    let mut values: Array<Value> = Array::new();
    for index in indices(0..arguments.len()) {
        let Ok(value) = evaluated(asked, (asked.context, arguments.get(index)), world).await else {
            return Ok(None);
        };
        values = values.with(value, world);
    }
    Ok(
        match call_result((here, reader), (false, function), (closure, values)).await {
            Ok((_, None, Some(result))) => Some(result),
            _ => None,
        },
    )
}

/// What a call of `function` builds.
#[waits]
fn builds<'w, 'b>(
    here: Here<'w, 'b>,
    function: luminus_terms::Term,
    world: &'w World<'b>,
) -> Result<Builds, Refusal> {
    let source = here.asked.source;
    let Form::Mention(target, site) = world.source(source).form(function) else {
        return Ok(Builds::Nothing);
    };
    let (global, _) = here
        .reader()
        .global(source, crate::values::Instance::OWN, target, site);
    let clock = here.asked.clock;
    let read = move |member| {
        whole_declaration_of(
            clock,
            crate::values::Global {
                source: global.source,
                member,
            },
            crate::member_facts::MemberFact::Signature,
            world,
        )
    };
    Ok(
        match read(global.member)
            .await?
            .map_err(|wrong| here.refuse(wrong))?
        {
            Some((Declaration::Former { .. }, _)) => Builds::Former,
            Some((Declaration::Constructor { former, .. }, _)) => {
                match read(former).await?.map_err(|wrong| here.refuse(wrong))? {
                    Some((Declaration::Former { parameters, .. }, _)) => {
                        Builds::Constructor { parameters }
                    }
                    _ => Builds::Nothing,
                }
            }
            _ => Builds::Nothing,
        },
    )
}

/// Whether the binder `index` of the function type of `closure` is
/// written a key.
fn binder_key(world: &World<'_>, closure: crate::values::Closure, index: usize) -> bool {
    type_binder(world, closure, index).is_some_and(|binder| binder.constant)
}

/// The binder `index` of the function type of `closure`, as written.
fn type_binder(
    world: &World<'_>,
    closure: crate::values::Closure,
    index: usize,
) -> Option<luminus_terms::Binder> {
    match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } if index < binders.len() => Some(binders.get(index)),
        _ => None,
    }
}

/// What a function type's binders before the one in work are: whether
/// each runs, which the type of a key may not name.
#[derive(Clone, Copy, Default)]
struct Running(Array<bool>);

impl Running {
    /// Notes whether the next binder runs.
    fn note(&mut self, world: &World<'_>, runs: bool) {
        self.0 = self.0.with(runs, world);
    }

    /// Refuses the binder `index` of `binders`, a key, where its type
    /// names a binder before it that runs.
    fn key<R: Copy>(
        &self,
        here: Here<'_, '_, R>,
        (binders, index): (Binders<'_>, usize),
    ) -> Result<(), Refusal> {
        let named = parameters_named(
            here.world.source(here.asked.source),
            binders.get(index).type_,
            index as u32,
        );
        match named
            .iter()
            .zip(self.0.read(here.world))
            .any(|(named, runs)| *named && *runs)
        {
            true => Err(here.refuse(Wrong::KeyOutOfPlace)),
            false => Ok(()),
        }
    }
}

/// Refuses a function the checker runs, of `kind`, that is not the
/// whole value of a definition (`whole`): its result `constant U` is
/// chosen where a definition is compiled.
fn function_kind<R: Copy>(here: Here<'_, '_, R>, kind: Kind, whole: bool) -> Result<(), Refusal> {
    match kind == Kind::Checked && !whole {
        true => Err(here.refuse(Wrong::KeyOutOfPlace)),
        false => Ok(()),
    }
}

/// The type of a binder written `type_term` in `context`, its type
/// `type_type` checked to be a type, and whether the binder is closed, as
/// `function_binder` says.
#[waits]
fn binder_checked<'w, 'b>(
    here: Here<'w, 'b>,
    (type_type, context, type_term): (Value, Context, Term),
    keys: (bool, bool),
    (kind, whole): (Kind, bool),
) -> Result<(Value, bool), Refusal> {
    here.sort_level(type_type)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let type_ = here
        .evaluate(context, type_term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let closed = function_binder(here, keys, (kind, whole), context, type_).await?;
    Ok((type_, closed))
}

/// The type of the next binder of `closure`, the arguments before it
/// `values`, and whether a binder `read` as erased is one by its `mark`
/// and type.
#[waits]
fn argument_binder<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    (closure, values): (Closure, Array<Value>),
    (read, mark): (bool, Option<Class>),
) -> Result<(Value, bool), Wrong> {
    let type_ = reader.binder_type(closure, values.read(here.world)).await?;
    let erased = read && erased_binder(here.reader(), mark, type_).await?;
    Ok((type_, erased))
}

/// The value of the function of a call, the name of a join point where
/// `join`, given `values`; the question of its type where it is the
/// member stated `outer`, or else its result under `closure`.
#[waits]
fn call_result<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    (join, function): (bool, Term),
    (closure, values): (Closure, Array<Value>),
) -> Result<(Value, Option<OuterResult>, Option<Value>), Wrong> {
    let world = here.world;
    let given = values.read(world);
    let value = match join {
        true => world.store.variable(0),
        false => here.evaluate(here.asked.context, function).await?,
    };
    let outer = world
        .outer_result(reader, here.asked, (value, given))
        .await?;
    let result = match outer {
        Some(_) => None,
        None => Some(reader.result(closure, given).await?),
    };
    Ok((value, outer, result))
}

/// Checks a binder of a function, written a key where `written`, against
/// the binder of its type, a key where `asked`, of `type_` read in
/// `context`: the two agree, and what is chosen at compile time stands
/// only on the whole value of a definition (`whole`), of `kind`. Says
/// whether the binder is closed: a key, a binder chosen at compile time,
/// or one of a function the checker runs.
#[waits]
fn function_binder<'w, 'b>(
    here: Here<'w, 'b>,
    (written, asked): (bool, bool),
    (kind, whole): (Kind, bool),
    context: Context,
    type_: Value,
) -> Result<bool, Refusal> {
    if written != asked {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    let chosen = kind == Kind::Runs
        && chosen_type(here.reader_in(context), type_)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
    if !whole && (written || chosen) {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    Ok(written || chosen || kind == Kind::Checked)
}

/// Refuses the argument of a key of the join point named at `level`,
/// given where this question stands, inside a branch on a subject the
/// checker does not compute that starts after the join point.
fn decided_since<R: Copy>(here: Here<'_, '_, R>, level: u32) -> Result<(), Refusal> {
    match here.world.undecided(here.asked.context) {
        Some(depth) if depth > level => Err(here.refuse(Wrong::UndecidedPath)),
        _ => Ok(()),
    }
}

/// Whether each parameter of a function checked against the function
/// type of `closure` is a variable of the program to rule 6: each is,
/// but for a key, a binder held `ghost`, one the type calls through, and
/// any of a function that gives a type.
fn parameters(world: &World<'_>, closure: Closure) -> Vec<bool> {
    let block = world.source(closure.source);
    let Form::FunctionType {
        binders, result, ..
    } = block.form(closure.term)
    else {
        return Vec::new();
    };
    // The body of a function that gives a type is a type, where nothing
    // runs (rule 3 of Rules).
    let gives_type = matches!(block.form(result), Form::Sort(..));
    let through = calls_through(block, closure.term);
    (0..binders.len())
        .map(|position| {
            let binder = binders.get(position);
            !gives_type
                && binder.mark != Some(Class::Ghost)
                && !binder.constant
                && !through.contains(&(position as u32))
        })
        .collect()
}
