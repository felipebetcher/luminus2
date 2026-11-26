//! The copies a block demands (`language/compilation.md`, Layout and
//! Instances; `language/values.md`, Constants and keys): a definition
//! that runs is compiled once for each value of its instance binders
//! (its keys, its binders of a sort or of a family of types:
//! `compile_time::chosen_type`), and each copy the compiled code reaches has a
//! layout for each binder it holds in the program, and computes what the
//! checker computes.
//!
//! **A copy** is a question (`Copied`): a definition that runs at the
//! value of each instance binder. It is the value of the definition
//! applied to those values, where each other binder is the variable of
//! its level: so two copies are one where the definition is one and each
//! value is one handle of the store (Zig keys an instance by its owner
//! and its interned arguments, `InternPool.getFuncInstance`; rustc by a
//! definition and its generic arguments, `MonoItem`), and two that differ
//! only in a variable of the program are one. The engine keeps each
//! answer, so a copy reached on many paths is read once, and a copy met
//! again inside its own reading is answered by its assumption, that it
//! stands: the cycles of the block in work were checked not to grow
//! first (`termination/instances.rs`), and each block below was admitted.
//!
//! **Its own reading.** Each definition of the block in work that runs
//! is asked at its own binders, each instance binder a variable no
//! program gives (`Bound::Constant`). There a layout stuck where its
//! type names such a variable waits for the copies, which give them
//! values. What the
//! checker computes is computed there as at any copy, where the block is
//! whole: a `constant` binding, the argument of a key and a call of a
//! function the checker runs come to value forms, stopped only at the
//! instance binders (`constants.rs`). A copy it reaches that does not
//! stand is said at the call that demanded it, in the member the block
//! holds, as what stopped the copy: the place where the program can
//! change the values it was made at (`language/compilation.md`,
//! Instances).
//!
//! **The reading** walks the parts of the body that run, as evaluation
//! reads them under the copy's values, on a stack (`Form::parts_as`
//! names the parts of any form the walk does not open):
//!
//! - a binder in the program, held `linear` or `free` at the copy (of a
//!   function that runs, a binding of a sequence), has a layout
//!   (`layout.rs`): laid out, or stuck where its type names an instance
//!   binder not given (`NoLayout`, LUS6002);
//! - the argument of a key at a call that runs, at a copy the argument
//!   of any instance binder, a `constant` binding and a call of a
//!   function the checker runs come to value forms
//!   (`compile_time::value_form`);
//! - a call of a definition that runs whose instance arguments are
//!   value forms naming no variable asks that copy;
//! - a call of a declared function erases at the copy no binder that is
//!   in the program as declared, and a `match` of several branches looks
//!   at no binder of the definition the copy erases (`ErasesRead`,
//!   LUS6008);
//! - a `match`, and a statement that takes apart a value, whose subject
//!   the copy knows go on in its constructor's branch alone; the fields
//!   of one on a subject that names only instance binders are no
//!   variables of the program either.
//!
//! The type of a field a walk binds where the subject is not known is
//! not read: it stands as a sort, which only a layout stuck at it reads,
//! as a variable that is no instance binder.
//!
//! Time: for each copy, its body once, beside what evaluation, `layout`,
//! the classes of the binders and the computed parts cost. Space: the
//! copies asked, each a value of the store, and a stack of the parts of
//! a body still to read.

use crate::evaluate::Reader;
use crate::member_facts::{DeclarationPart, whole_declaration_of};
use luminus_rules::{
    Array, Datum, Feature, InRun, PlacedNowhere, Question, Refusal, Region, ask, indices, region,
    waits,
};

use luminus_terms::Terms;
use luminus_terms::crossing::{CType, CrossingRefused, Place as CrossingPlace, Prototype};
use luminus_terms::{
    BranchForm, Class, Declaration, Ends, Form, Kind, Kinded, Member, Role, SequenceStatement,
    Stating, Term,
};

use crate::World;
use crate::compile_time::{chosen_type, value_form};
use crate::features::Here;
use crate::features::answers::{Hold, hold_of};
use crate::layout::{Inside, Laid, layout_answered};
use crate::values::{
    Closure, Elimination, Global, Head, HolesThrough, Instance, Node, Source, Spine, Value,
    WeakHead,
};
use crate::world::{Asked, Clock, Context, Standing, Variable, Wrong};

pub struct Copies;
impl Feature for Copies {}

/// Whether a copy stands: the value of a definition that runs at its
/// instance arguments, each other binder the variable of its level.
#[derive(Clone, Copy, Debug, luminus_rules::Identity, Datum, PlacedNowhere)]
pub struct Copied(Value);

impl crate::features::block::AtTheEnd for Copied {}

impl Question for Copied {
    type Answer = ();
    type Owner = Copies;
    // A copy met inside its own reading stands where the rest of it does.
    fn assumption(self) -> Option<()> {
        Some(())
    }
}

/// The copy of `global` under `instance` at `arguments`.
fn copy_of(
    world: &World<'_>,
    (global, instance): (Global, Instance),
    arguments: &[Value],
) -> Value {
    let store = &world.store;
    store.value(Node::Waits {
        head: Head::Global(global, instance).into(),
        spine: store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
    })
}

/// The body of a definition whose value is a function that runs, with
/// the source its terms are in.
#[waits]
fn runs<'w, 'b>(
    (clock, global): (Clock, Global),
    world: &'w World<'b>,
) -> Result<Result<Option<(Term, Source)>, Wrong>, Refusal> {
    let declared = whole_declaration_of(clock, global, DeclarationPart::Body, world).await?;
    let Ok(Some((Declaration::Definition { body, .. }, source))) = declared else {
        return Ok(declared.map(|_| None));
    };
    Ok(Ok(matches!(
        world.source(source).form(body),
        Form::Function {
            kind: Kinded::Is(Kind::Runs),
            ..
        }
    )
    .then_some((body, source))))
}

/// Whether a binder of a function type or a function is written a key,
/// and its mark.
fn binder_of(world: &World<'_>, closure: Closure, index: usize) -> (bool, Option<Class>) {
    match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } | Form::Function { binders, .. }
            if index < binders.len() =>
        {
            let binder = binders.get(index);
            (binder.constant, binder.mark)
        }
        _ => (false, None),
    }
}

/// Whether a binder held `hold` is in the program: it has a cell.
fn in_program(hold: Hold) -> bool {
    matches!(hold, Hold::Free | Hold::Linear)
}

/// What a copy reads: the definition's block and instance, and the
/// member its faults name.
#[derive(Clone, Copy)]
struct Reading {
    source: Source,
    instance: Instance,
    member: Member,
    /// Where the block is whole: a copy is computed at its end.
    clock: Clock,
}

impl Reading {
    /// The question a fault of `term`, read in `context`, is placed at.
    fn at(self, term: Term, context: Context) -> Asked {
        Asked {
            term,
            source: self.source,
            context,
            expected: None,
            member: self.member,
            clock: self.clock,
            whole: None,
            node: None,
        }
    }

    /// The value of `term` in `context`.
    #[waits]
    fn evaluate<'w, 'b>(
        self,
        here: Here<'w, 'b>,
        context: Context,
        term: Term,
    ) -> Result<Value, Wrong> {
        let environment = here.world.environment(context);
        here.reader_in(context)
            .evaluate(self.source, self.instance, environment, term)
            .await
    }
}

impl Reading {
    /// The type `type_` of a binder at the copy, read in `context`, and as
    /// declared, read in `declared`; and whether it is chosen at compile
    /// time.
    #[waits]
    fn binder_at_copy<'w, 'b>(
        self,
        here: Here<'w, 'b>,
        (context, declared): (Context, Context),
        type_: Term,
    ) -> Result<(Value, Value, bool), Wrong> {
        let at_copy = self.evaluate(here, context, type_).await?;
        let declared_type = self.evaluate(here, declared, type_).await?;
        let chosen = chosen_type(here.reader_in(context), at_copy).await?;
        Ok((at_copy, declared_type, chosen))
    }

    /// The function of a call as written, read in `context`, its callee
    /// at its weak head, and the values of its arguments.
    #[waits]
    fn call_read<'w, 'b, 't>(
        self,
        (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
        context: Context,
        (function, arguments): (Term, Terms<'t>),
    ) -> Result<(HolesThrough, WeakHead, Vec<Value>), Wrong> {
        let written = self.evaluate(here, context, function).await?;
        let callee = reader.weak_head(written).await?;
        let written = reader.holes_read(written).await?;
        let mut values: &[Value] = &[];
        for at in 0..arguments.len() {
            let value = self.evaluate(here, context, arguments.get(at)).await?;
            values = here.with(values, value);
        }
        Ok((written, callee, values.to_vec()))
    }

    /// That the value of the call `term`, read in `context`, is of a form
    /// a value takes.
    #[waits]
    fn call_formed<'w, 'b>(
        self,
        here: Here<'w, 'b>,
        context: Context,
        term: Term,
    ) -> Result<(), Wrong> {
        let call = self.evaluate(here, context, term).await?;
        value_form(here.reader(), call, None).await
    }

    /// The value of `term`, read in `context`, at its weak head.
    #[waits]
    fn head_of<'w, 'b>(
        self,
        (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
        context: Context,
        term: Term,
    ) -> Result<WeakHead, Wrong> {
        let value = self.evaluate(here, context, term).await?;
        reader.weak_head(value).await
    }

    /// The type declared of a binding and the value bound, read in
    /// `context`.
    #[waits]
    fn bound_read<'w, 'b>(
        self,
        here: Here<'w, 'b>,
        context: Context,
        (type_, value): (Term, Term),
    ) -> Result<(Value, Value), Wrong> {
        let declared = self.evaluate(here, context, type_).await?;
        let bound = self.evaluate(here, context, value).await?;
        Ok((declared, bound))
    }

    /// The first `count` fields of the value of `value`, read in `context`.
    #[waits]
    fn opened_fields<'w, 'b>(
        self,
        (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
        context: Context,
        (value, count): (Term, usize),
    ) -> Result<Vec<Value>, Wrong> {
        let opened = self.evaluate(here, context, value).await?;
        let mut fields: &[Value] = &[];
        for field in 0..count {
            let value = reader.project(opened, field as u32).await?;
            fields = reader.with(fields, value);
        }
        Ok(fields.to_vec())
    }

    /// The context a join point of `type_` is bound in, read after
    /// `outer`, and the context after its parameters where it is a label
    /// whose parameters are names of the rest.
    #[waits]
    fn joined<'w, 'b, 't>(
        self,
        (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
        outer: Context,
        (type_, ends): (Term, Ends<'t>),
    ) -> Result<(Context, Context), Wrong> {
        let world = here.world;
        let store = &world.store;
        let joined = self.evaluate(here, outer, type_).await?;
        let mut inner = world.bind(outer, joined, None);
        let at_value = inner;
        // A label: its parameters are names of the rest.
        if let Ends::Rest(names) = ends {
            let head = reader.weak_head(joined).await?;
            let closure = match store.node(head) {
                Node::FunctionType { closure, .. } => Some(closure),
                _ => None,
            };
            let mut variables: &[Value] = &[];
            for _ in 0..names.len() {
                let type_ = match closure {
                    Some(closure) if variables.len() < reader.binders(closure) => Some(
                        here.reader_in(inner)
                            .binder_type(closure, variables)
                            .await?,
                    ),
                    _ => None,
                };
                let level = world.depth(inner);
                inner = match type_ {
                    Some(type_) => world.bind(inner, type_, None),
                    None => bind_names(world, inner, 1, &[], false),
                };
                variables = here.with(variables, store.variable(level));
            }
        }
        Ok((at_value, inner))
    }
}

/// One step of a copy's walk.
#[waits]
fn walked() {}

/// Whether a binder of `type_`, read by `reader` in `context`, with no
/// layout waits for the copies: what names a variable the context says
/// is closed, an instance binder, whose value each copy gives. Its class
/// and its layout are known once the instance binders are, so each copy
/// reads them (`language/compilation.md`, Layout): `Tree(T, n)` of a
/// `Type` binder `T` has none at `u64` and is `ghost` at `Natural`.
#[waits]
fn waits_for_copies<'w, 'b>(
    reader: Reader<'w, 'b>,
    (context, type_): (Context, Value),
) -> Result<bool, Wrong> {
    let world = reader.world;
    let names = reader.freeze(&world.named(type_).await?);
    for &name in names {
        if world
            .closed_variable(reader.region, reader.clock, context, name)
            .await?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `value` names variables, read in `context`, and each is closed.
#[waits]
fn named_closed<'w, 'b>(
    world: &'w World<'b>,
    region: Region<'w>,
    (clock, context): (Clock, Context),
    value: Value,
) -> Result<bool, Wrong> {
    let names = region.freeze(&world.named(value).await?);
    Ok(!names.is_empty() && world.all_closed(region, clock, context, names).await?)
}

/// The function type of a callee, at its weak head `callee`: of the
/// member `named` as declared, of the variable it is as its context
/// says, or of a function written in place.
#[waits]
fn callee_type<'w, 'b>(
    reader: Reader<'w, 'b>,
    context: Context,
    (callee, named): (WeakHead, Option<(Global, Instance)>),
) -> Result<Option<(Kind, Closure)>, Wrong> {
    let world = reader.world;
    let store = &world.store;
    Ok(match (store.node(callee), named) {
        (_, Some((global, instance))) => {
            let declared = reader.declared_type(global, instance).await?;
            let declared = reader.weak_head(declared).await?;
            match store.node(declared) {
                Node::FunctionType { kind, closure } => Some((reader.kind(kind).await?, closure)),
                _ => None,
            }
        }
        (
            Node::Waits {
                head: Head::Variable(level),
                spine,
            },
            None,
        ) if spine == Spine::NONE => {
            match world.variable_node(context, level).map(|node| node.type_) {
                Some(type_) => {
                    let type_ = reader.weak_head(type_).await?;
                    match store.node(type_) {
                        Node::FunctionType { kind, closure } => {
                            Some((reader.kind(kind).await?, closure))
                        }
                        _ => None,
                    }
                }
                None => None,
            }
        }
        (Node::Function { kind, closure }, None) => Some((reader.kind(kind).await?, closure)),
        _ => None,
    })
}

/// The type of the binder `index` of `closure`, the arguments before it
/// those of `before`, and whether it is chosen at compile time: a key,
/// or of a type that chooses; a value chosen of a copy that is not the
/// own reading is of a form a value takes.
#[waits]
fn argument_chosen<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    (closure, before, index): (Closure, Array<Value>, usize),
    (key, own): (bool, bool),
) -> Result<(Value, bool), Wrong> {
    let before = before.read(here.world);
    let type_ = reader.binder_type(closure, &before[..index]).await?;
    let chosen = key || chosen_type(reader, type_).await?;
    if chosen && (key || !own) {
        value_form(here.reader(), before[index], Some(type_)).await?;
    }
    Ok((type_, chosen))
}

/// Whether no instance argument names a variable.
#[waits]
fn instances_known<'w, 'b>(
    world: &'w World<'b>,
    instances: Array<Option<Value>>,
) -> Result<bool, Wrong> {
    let instances = instances.read(world);
    let mut known = true;
    for at in 0..instances.len() {
        if let Some(value) = instances[at] {
            known &= world.named(value).await?.is_empty();
        }
    }
    Ok(known)
}

/// The type of a binder of `closure` at the copy, the arguments before it
/// `at`, and as declared, read in `as_declared` after the variables
/// `before`.
#[waits]
fn binder_as_declared<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    closure: Closure,
    (at, as_declared, before): (Array<Value>, Context, Array<Value>),
) -> Result<(Value, Value), Wrong> {
    let world = here.world;
    let at_copy = reader.binder_type(closure, at.read(world)).await?;
    let declared_type = here
        .reader_in(as_declared)
        .binder_type(closure, before.read(world))
        .await?;
    Ok((at_copy, declared_type))
}

/// Binds `count` names in `context`, the last `given.len()` of the
/// first ones to those values and the others to new variables; each
/// one no variable of the program where `closed`.
fn bind_names(
    world: &World<'_>,
    mut context: Context,
    count: usize,
    given: &[Value],
    closed: bool,
) -> Context {
    let unknown = world.store.value(Node::Sort {
        class: None,
        level: world.store.lowest(),
    });
    for index in 0..count {
        let variable = match closed {
            true => Variable::CONSTANT,
            false => Variable::CLOSED,
        };
        context = world.bind_variable(context, (unknown, given.get(index).copied()), variable);
    }
    context
}

/// The context of a branch of `form` given `arguments` of its
/// constructor, its fields the last of them.
fn known_branch(
    world: &World<'_>,
    context: Context,
    arguments: &[Value],
    form: BranchForm<'_>,
) -> Context {
    let fields = form.fields();
    let given = &arguments[arguments.len().saturating_sub(fields)..];
    bind_names(world, context, form.names.len(), given, false)
}

/// The layout of a type of a binder in the program, read in `context`
/// where `asked` is, with its C type where `crossing`; none where it waits
/// for the copies (`waits_for_copies`). Refused where it is stuck
/// otherwise. The layout is asked as its question.
#[waits]
fn laid_out<'w, 'b>(
    asked: Asked,
    (context, type_): (Context, Value),
    crossing: bool,
    world: &'w World<'b>,
) -> Result<Option<Laid>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let refuse = move |wrong| here.refuse(wrong);
    let Some(call) = world.stated(Stating::Layout, None) else {
        return Ok(None);
    };
    let reader = here.reader_in(context);
    let read = (call, Inside::NONE, crossing, reader.under(type_));
    let laid = layout_answered(read, world).await?;
    if let Ok(laid) = laid.map_err(refuse)? {
        return Ok(Some(laid));
    }
    // A call through an instance binder, as `F(n)`, is read again in each
    // copy, where `F` is known.
    let waits = waits_for_copies(reader, (context, type_))
        .await
        .map_err(refuse)?;
    match waits {
        true => Ok(None),
        false => Err(refuse(Wrong::NoLayout)),
    }
}

/// The copy of `global` at `arguments` stands.
#[waits]
pub(crate) fn copied<'w, 'b>(question: Copied, world: &'w World<'b>) -> Result<(), Refusal> {
    let store = &world.store;
    let region = region().await;
    // The copy and its arguments, each hole at a head read through.
    let holes = world.reader_in(region, Clock::FINISHED, Context::EMPTY);
    let copy = holes
        .holes_read(question.0)
        .await
        .map_err(|wrong| world.block_fault(None, wrong))?;
    let Node::Waits {
        head: Head::Global(global, instance),
        spine,
    } = store.node(copy)
    else {
        return Err(world.block_fault(None, Wrong::Malformed));
    };
    let arguments = match store.eliminations(spine)[..] {
        [Elimination::Apply(arguments)] => store.list(arguments),
        _ => return Err(world.block_fault(None, Wrong::Malformed)),
    };
    let clock = Clock::whole(crate::features::block::Ends::of(question));
    let Some((body, source)) = runs((clock, global), world)
        .await?
        .map_err(|wrong| world.block_fault(None, wrong))?
    else {
        return Ok(());
    };
    let block = world.source(source);
    let Form::Function {
        binders,
        body: inside,
        ..
    } = block.form(body)
    else {
        return Err(world.block_fault(None, Wrong::Malformed));
    };
    // Each argument that is the variable of its level.
    let mut variables: &[bool] = &[];
    for level in 0..arguments.len() {
        let argument = holes
            .holes_read(arguments[level])
            .await
            .map_err(|wrong| world.block_fault(None, wrong))?;
        let variable = store.variable_level(argument) == Some(level as u32);
        variables = holes.with(variables, variable);
    }
    let own = global.source == Source::Work && variables.iter().all(|&variable| variable);
    let reading = Reading {
        source,
        instance,
        // A fault of a copy of another block is placed again at the call
        // that demanded it.
        member: match global.source {
            Source::Work | Source::Written => global.member,
            Source::Imported(_) => Member::of_index(0),
        },
        clock,
    };
    // The binders, each at the copy and as declared, where its class may
    // differ: the levels the copy erases.
    let mut context = Context::EMPTY;
    let mut declared = Context::EMPTY;
    let mut erased: Array<u32> = Array::new();
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        let here = Here::new(world, reading.at(binder.type_, context)).in_run(region);
        let (type_, declared_type, chosen) = reading
            .binder_at_copy(here, (context, declared), binder.type_)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        if binder.constant || chosen {
            let argument = arguments.get(index).copied();
            let given = argument.filter(|_| !variables.get(index).copied().unwrap_or(false));
            context = world.bind_variable(context, (type_, given), Variable::CONSTANT);
            declared = world.bind_variable(declared, (declared_type, None), Variable::CONSTANT);
            continue;
        }
        let hold = hold_of(
            here.asked,
            (type_, context, binder.mark, Standing::Runs),
            world,
        )
        .await?;
        if in_program(hold) {
            laid_out(here.asked, (context, type_), false, world).await?;
        } else if !own {
            let as_declared = hold_of(
                here.asked,
                (declared_type, declared, binder.mark, Standing::Runs),
                world,
            )
            .await?;
            if in_program(as_declared) {
                erased = erased.with(index as u32, world);
            }
        }
        context = world.bind(context, type_, None);
        declared = world.bind(declared, declared_type, None);
    }
    let mut parts = Array::of([(inside, context)], world);
    while let Some(&(term, context)) = parts.read(world).last() {
        parts = parts.prefix(parts.len() - 1);
        let here = Here::new(world, reading.at(term, context)).in_run(region);
        walked().await;
        match block.form(term) {
            Form::Function {
                kind,
                binders,
                body,
            } => {
                // A function that runs is code; any other is not.
                if kind != Kinded::Is(Kind::Runs) {
                    continue;
                }
                let mut inner = context;
                for index in indices(0..binders.len()) {
                    let binder = binders.get(index);
                    let here = Here::new(world, reading.at(binder.type_, inner)).in_run(region);
                    let type_ = reading
                        .evaluate(here, inner, binder.type_)
                        .await
                        .map_err(|wrong| here.refuse(wrong))?;
                    let hold = hold_of(
                        here.asked,
                        (type_, inner, binder.mark, Standing::Runs),
                        world,
                    )
                    .await?;
                    if in_program(hold) {
                        laid_out(here.asked, (inner, type_), false, world).await?;
                    }
                    inner = world.bind(inner, type_, None);
                }
                parts = parts.with((body, inner), world);
            }
            Form::Application {
                function,
                arguments,
            } => {
                if !matches!(block.form(function), Form::Mention(..) | Form::Variable(_)) {
                    parts = parts.with((function, context), world);
                }
                let reader = here.reader_in(context);
                // The definition the callee names, as written: its head
                // opened would be the function it is.
                let (written, callee, values) = {
                    let (written, callee, values) = reading
                        .call_read((here, reader), context, (function, arguments))
                        .await
                        .map_err(|wrong| here.refuse(wrong))?;
                    (written, callee, Array::of(values, world))
                };
                let named = match store.node(written) {
                    Node::Waits {
                        head: Head::Global(global, instance),
                        spine,
                    } if spine == Spine::NONE => Some((global, instance)),
                    Node::Rigid {
                        global,
                        instance,
                        arguments,
                    } if store.list(arguments).is_empty() => Some((global, instance)),
                    _ => None,
                };
                let type_ = callee_type(reader, context, (callee, named))
                    .await
                    .map_err(|wrong| here.refuse(wrong))?;
                // A callee whose binders are not known: what it is given
                // is walked as code.
                let Some((kind, closure)) = type_ else {
                    parts =
                        parts.extended(arguments.iter().map(|argument| (argument, context)), world);
                    continue;
                };
                match kind {
                    Kind::Runs => {}
                    // A call of a function the checker runs is computed.
                    Kind::Checked => {
                        reading
                            .call_formed(here, context, term)
                            .await
                            .map_err(|wrong| here.refuse(wrong))?;
                        continue;
                    }
                    // A call of an erased or a tracked function is no code.
                    Kind::Erased | Kind::Tracked => continue,
                }
                let count = reader.binders(closure);
                let mut instances: Array<Option<Value>> = Array::new();
                for index in indices(0..arguments.len()) {
                    let argument = arguments.get(index);
                    if index >= count {
                        parts = parts.with((argument, context), world);
                        continue;
                    }
                    let here = Here::new(world, reading.at(argument, context)).in_run(region);
                    let (key, mark) = binder_of(world, closure, index);
                    let before = values.prefix(index + 1);
                    let (type_, chosen) =
                        argument_chosen((here, reader), (closure, before, index), (key, own))
                            .await
                            .map_err(|wrong| here.refuse(wrong))?;
                    if chosen {
                        instances = instances.with(Some(values.read(world)[index]), world);
                        continue;
                    }
                    instances = instances.with(None, world);
                    let hold =
                        hold_of(here.asked, (type_, context, mark, Standing::Runs), world).await?;
                    if in_program(hold) {
                        parts = parts.with((argument, context), world);
                    }
                }
                let Some(named) = named else {
                    continue;
                };
                let declaration =
                    whole_declaration_of(clock, named.0, DeclarationPart::Body, world)
                        .await?
                        .map_err(|wrong| world.fault(here.asked, wrong))?;
                let runs_named = match declaration {
                    Some((Declaration::Definition { .. }, _))
                        if instances.read(world).iter().any(Option::is_some) =>
                    {
                        runs((clock, named.0), world)
                            .await?
                            .map_err(|wrong| world.fault(here.asked, wrong))?
                            .is_some()
                    }
                    _ => false,
                };
                match declaration {
                    Some((Declaration::Definition { .. }, _)) if runs_named => {
                        // Instance arguments that name a variable wait
                        // for the copies of this definition.
                        let known = instances_known(world, instances)
                            .await
                            .map_err(|wrong| here.refuse(wrong))?;
                        if !known {
                            continue;
                        }
                        let copy = {
                            let given: Vec<Value> = instances
                                .read(world)
                                .iter()
                                .enumerate()
                                .map(|(level, value)| {
                                    value.unwrap_or_else(|| store.variable(level as u32))
                                })
                                .collect();
                            Copied(copy_of(world, named, &given))
                        };
                        ask(copy)
                            .await
                            .map_err(|refusal| match world.fault_of(refusal) {
                                Some(fault) => here.refuse(fault.wrong),
                                None => refusal,
                            })?;
                    }
                    // A declared function erases at the copy no binder in
                    // the program as declared.
                    Some((Declaration::External { .. }, _)) if !own => {
                        let mut as_declared = Context::EMPTY;
                        let mut variables = Array::new();
                        let given = values.len().min(count);
                        for index in indices(0..given) {
                            let (_, mark) = binder_of(world, closure, index);
                            let (at, before) = (values.prefix(index), variables);
                            let (at_copy, declared_type) = binder_as_declared(
                                (here, reader),
                                closure,
                                (at, as_declared, before),
                            )
                            .await
                            .map_err(|wrong| here.refuse(wrong))?;
                            if !matches!(mark, Some(Class::Ghost | Class::Tracked)) {
                                let hold = hold_of(
                                    here.asked,
                                    (at_copy, context, mark, Standing::Runs),
                                    world,
                                )
                                .await?;
                                let was = hold_of(
                                    here.asked,
                                    (declared_type, as_declared, mark, Standing::Runs),
                                    world,
                                )
                                .await?;
                                if in_program(was) && !in_program(hold) {
                                    return Err(here.refuse(Wrong::ErasesRead));
                                }
                            }
                            variables = variables.with(store.variable(index as u32), world);
                            as_declared = world.bind(as_declared, declared_type, None);
                        }
                    }
                    _ => {}
                }
            }
            Form::Match {
                scrutinee,
                branches,
                default,
                ..
            } => {
                parts = parts.with((scrutinee, context), world);
                let reader = here.reader_in(context);
                let refuse = move |wrong| here.refuse(wrong);
                let value = reading
                    .head_of((here, reader), context, scrutinee)
                    .await
                    .map_err(|wrong| here.refuse(wrong))?;
                let arms = branches.len() + usize::from(default.is_some());
                if let Node::Waits {
                    head: Head::Variable(level),
                    spine,
                } = store.node(value)
                    && spine == Spine::NONE
                    && arms > 1
                    && erased.read(world).contains(&level)
                {
                    return Err(refuse(Wrong::ErasesRead));
                }
                let rigid = reader
                    .rigid_parts(value)
                    .map(|(constructor, _, arguments)| (constructor, Array::of(arguments, world)));
                let declared = match rigid {
                    Some((constructor, ..)) => {
                        whole_declaration_of(clock, constructor, DeclarationPart::Signature, world)
                            .await?
                            .map_err(refuse)?
                    }
                    None => None,
                };
                if let Some((_, arguments)) = rigid
                    && let Some((Declaration::Constructor { number, .. }, _)) = declared
                {
                    if let Some(branch) = branches.get(number).or(default) {
                        let form = block.branch_form(branch);
                        parts = parts.with(
                            (
                                form.body,
                                known_branch(world, context, arguments.read(world), form),
                            ),
                            world,
                        );
                    }
                    continue;
                }
                let closed = named_closed(world, region, (clock, context), value.value())
                    .await
                    .map_err(|wrong| here.refuse(wrong))?;
                for branch in branches.iter().map(|(_, branch)| branch).chain(default) {
                    let form = block.branch_form(branch);
                    let inner = bind_names(world, context, form.names.len(), &[], closed);
                    parts = parts.with((form.body, inner), world);
                }
            }
            Form::Sequence { statements, result } => {
                let mut inner = context;
                let mut ended = false;
                let mut cursor = statements.start().word();
                while let Some((statement, next)) = statements.read(statements.at(cursor)) {
                    cursor = next.word();
                    let here = Here::new(world, reading.at(term, inner)).in_run(region);
                    let reader = here.reader_in(inner);
                    match statement {
                        SequenceStatement::Bind {
                            type_,
                            mark,
                            constant,
                            value,
                            ..
                        } => {
                            let here = Here::new(world, reading.at(type_, inner)).in_run(region);
                            let (declared, bound) = reading
                                .bound_read(here, inner, (type_, value))
                                .await
                                .map_err(|wrong| here.refuse(wrong))?;
                            if constant {
                                let at = Here::new(world, reading.at(value, inner)).in_run(region);
                                value_form(at.reader(), bound, Some(declared))
                                    .await
                                    .map_err(|wrong| at.refuse(wrong))?;
                                inner = world.bind_variable(
                                    inner,
                                    (declared, Some(bound)),
                                    Variable::CONSTANT,
                                );
                                continue;
                            }
                            let hold =
                                hold_of(here.asked, (declared, inner, mark, Standing::Runs), world)
                                    .await?;
                            if in_program(hold) {
                                laid_out(here.asked, (inner, declared), false, world).await?;
                                parts = parts.with((value, inner), world);
                            }
                            inner = world.bind(inner, declared, Some(bound));
                        }
                        SequenceStatement::Open { value, names } => {
                            parts = parts.with((value, inner), world);
                            let count = names.len();
                            let fields = reading
                                .opened_fields((here, reader), inner, (value, count))
                                .await
                                .map_err(|wrong| here.refuse(wrong))?;
                            inner = bind_names(world, inner, names.len(), &fields, false);
                        }
                        SequenceStatement::Take {
                            value,
                            constructor,
                            names,
                            hypotheses,
                            others,
                            default,
                            ..
                        } => {
                            parts = parts.with((value, inner), world);
                            let taken = reading
                                .head_of((here, reader), inner, value)
                                .await
                                .map_err(|wrong| here.refuse(wrong))?;
                            let rigid = reader.rigid_parts(taken).map(|(global, _, arguments)| {
                                (global, Array::of(arguments, world))
                            });
                            let known = match rigid {
                                Some((global, arguments)) => {
                                    match whole_declaration_of(
                                        clock,
                                        global,
                                        DeclarationPart::Signature,
                                        world,
                                    )
                                    .await?
                                    .map_err(|wrong| world.fault(here.asked, wrong))?
                                    {
                                        Some((Declaration::Constructor { number, .. }, _)) => {
                                            Some((number, arguments))
                                        }
                                        _ => None,
                                    }
                                }
                                None => None,
                            };
                            match known {
                                Some((number, arguments)) if number == constructor => {
                                    let arguments = arguments.read(world);
                                    let fields = names.len() - hypotheses.len();
                                    let given =
                                        &arguments[arguments.len().saturating_sub(fields)..];
                                    inner = bind_names(world, inner, names.len(), given, false);
                                }
                                // Of another constructor, the sequence is
                                // its branch.
                                Some((number, arguments)) => {
                                    if let Some(branch) = others.get(number).or(default) {
                                        let form = block.branch_form(branch);
                                        parts = parts.with(
                                            (
                                                form.body,
                                                known_branch(
                                                    world,
                                                    inner,
                                                    arguments.read(world),
                                                    form,
                                                ),
                                            ),
                                            world,
                                        );
                                    }
                                    ended = true;
                                    break;
                                }
                                None => {
                                    let closed =
                                        named_closed(world, region, (clock, inner), taken.value())
                                            .await
                                            .map_err(|wrong| here.refuse(wrong))?;
                                    for branch in
                                        others.iter().map(|(_, branch)| branch).chain(default)
                                    {
                                        let form = block.branch_form(branch);
                                        let names =
                                            bind_names(world, inner, form.names.len(), &[], closed);
                                        parts = parts.with((form.body, names), world);
                                    }
                                    inner = bind_names(world, inner, names.len(), &[], closed);
                                }
                            }
                        }
                        SequenceStatement::Join {
                            type_, value, ends, ..
                        } => {
                            let outer = inner;
                            let (at_value, after) = reading
                                .joined((here, reader), outer, (type_, ends))
                                .await
                                .map_err(|wrong| here.refuse(wrong))?;
                            parts = parts.with((value, at_value), world);
                            inner = after;
                        }
                    }
                }
                if !ended {
                    parts = parts.with((result, inner), world);
                }
            }
            // A term of any other form runs its parts that run, and no
            // other.
            form => {
                let mut running = Vec::new();
                form.parts_as(|branch| block.branch_form(branch), &mut |part, _, role| {
                    if role == Role::Runs {
                        running.push((part, context));
                    }
                });
                parts = parts.extended(running, world);
            }
        }
    }
    Ok(())
}

/// The own reading of `member` of the block in work, where it is a
/// definition that runs.
#[waits]
pub(crate) fn own_copy<'w, 'b>(
    member: Member,
    ends: crate::features::block::Ends,
    world: &'w World<'b>,
) -> Result<Option<Copied>, Refusal> {
    let global = Global {
        source: Source::Work,
        member,
    };
    let Some((body, source)) = runs((Clock::whole(ends), global), world)
        .await?
        .map_err(|wrong| world.member_fault(member, wrong))?
    else {
        return Ok(None);
    };
    let Form::Function { binders, .. } = world.source(source).form(body) else {
        return Ok(None);
    };
    let arguments: Vec<Value> = (0..binders.len() as u32)
        .map(|level| world.store.variable(level))
        .collect();
    Ok(Some(Copied(copy_of(
        world,
        (global, Instance::OWN),
        &arguments,
    ))))
}

/// The C type of a declared function of the block in work that runs, at
/// its own binders (`language/compilation.md`, Declared functions): asked
/// where the block is whole, as a copy is, by whoever knows the
/// declaration is a C symbol, not an instruction of the backend's table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct Crossed {
    pub member: Member,
}

impl crate::features::block::AtTheEnd for Crossed {}

impl Question for Crossed {
    type Answer = CrossesAs;
    type Owner = Copies;
}

/// The C type a declared function crosses as: none where it is no
/// function that runs, or where a binder's layout waits for the copies,
/// which give each its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct CrossesAs(Option<luminus_structures::Handle<Prototype>>);

impl World<'_> {
    /// The C type `crosses` holds, where it holds one.
    pub fn prototype(&self, crosses: CrossesAs) -> Option<&Prototype> {
        crosses.0.map(|prototype| self.prototypes.get(prototype))
    }
}

/// A value that crosses alone: an `Unaligned(T)` is `T`, since only a
/// struct is packed.
fn across(world: &World<'_>, c: luminus_structures::Handle<CType>) -> CType {
    let mut c = world.layouts.c_types.get(c).clone();
    while let CType::Unaligned(inner) = c {
        c = *inner;
    }
    c
}

/// The own reading of a declared function: each binder in the program
/// has a layout (`laid_out`), and its C type crosses (`Prototype`): the
/// binders with bytes in order, `...` where the declaration writes it,
/// and the result where it has bytes. A result with no layout, or a
/// binder whose layout waits for the copies, leaves it no C type of its
/// own. What does not cross is refused at
/// the binder, or at the result, that holds it, the first in the order of
/// the source.
#[waits]
pub(crate) fn crossed<'w, 'b>(
    question: Crossed,
    world: &'w World<'b>,
) -> Result<CrossesAs, Refusal> {
    let region = region().await;
    let member = question.member;
    let clock = Clock::whole(crate::features::block::Ends::of(question));
    let global = Global {
        source: Source::Work,
        member,
    };
    let declared = whole_declaration_of(clock, global, DeclarationPart::Signature, world)
        .await?
        .map_err(|wrong| world.member_fault(member, wrong))?;
    let Some((
        Declaration::External {
            type_, variadic, ..
        },
        source,
    )) = declared
    else {
        return Ok(CrossesAs(None));
    };
    let block = world.source(source);
    let Form::FunctionType {
        binders, result, ..
    } = block.form(type_)
    else {
        return Ok(CrossesAs(None));
    };
    let reading = Reading {
        source,
        instance: Instance::OWN,
        member,
        clock,
    };
    // A declared value, or a function that does not run, crosses as none.
    let here = Here::new(world, reading.at(type_, Context::EMPTY)).in_run(region);
    let head = reading
        .head_of((here, here.reader()), Context::EMPTY, type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { kind, .. } = world.store.node(head) else {
        return Ok(CrossesAs(None));
    };
    let kind = here
        .reader()
        .kind(kind)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if kind != Kind::Runs {
        return Ok(CrossesAs(None));
    }
    // Each parameter's C type, with where its binder's type is written.
    let mut parameters: Array<(luminus_structures::Handle<CType>, Term, Context)> = Array::new();
    let mut before = None;
    let mut own = true;
    let mut context = Context::EMPTY;
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        if variadic == Some(index as u32) {
            before = Some(parameters.len());
        }
        let here = Here::new(world, reading.at(binder.type_, context)).in_run(region);
        let type_ = reading
            .evaluate(here, context, binder.type_)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        let chosen = chosen_type(here.reader_in(context), type_)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        // A key and a binder chosen at compile time have no bytes: each
        // copy gives them values.
        if binder.constant || chosen {
            context = world.bind_variable(context, (type_, None), Variable::CONSTANT);
            continue;
        }
        let hold = hold_of(
            here.asked,
            (type_, context, binder.mark, Standing::Runs),
            world,
        )
        .await?;
        if in_program(hold) {
            match laid_out(here.asked, (context, type_), true, world).await? {
                Some(laid) if laid.size() > 0 => {
                    let c = laid.c().ok_or_else(|| here.refuse(Wrong::Malformed))?;
                    parameters = parameters.with((c, binder.type_, context), world);
                }
                Some(_) => {}
                None => own = false,
            }
        }
        context = world.bind(context, type_, None);
    }
    if variadic == Some(binders.len() as u32) {
        before = Some(parameters.len());
    }
    let here = Here::new(world, reading.at(result, context)).in_run(region);
    let result_type = reading
        .evaluate(here, context, result)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    // The result is no binder: where it has no layout the declaration has
    // no C type of its own, and nothing is refused.
    let call = world.stated(Stating::Layout, None);
    let laid = match call {
        Some(call) => {
            let reader = here.reader_in(context);
            let read = (call, Inside::NONE, true, reader.under(result_type));
            layout_answered(read, world)
                .await?
                .map_err(|wrong| here.refuse(wrong))?
                .ok()
        }
        None => None,
    };
    let result_c = match laid {
        Some(laid) if laid.size() > 0 => {
            Some(laid.c().ok_or_else(|| here.refuse(Wrong::Malformed))?)
        }
        Some(_) => None,
        None => {
            own = false;
            None
        }
    };
    if !own {
        return Ok(CrossesAs(None));
    }
    let parameters = parameters.read(world);
    let prototype = Prototype {
        parameters: parameters.iter().map(|&(c, ..)| across(world, c)).collect(),
        variadic: before,
        result: result_c.map(|c| across(world, c)),
    };
    if let Some(&(place, refused)) = prototype.refusals().first() {
        let wrong = match refused {
            CrossingRefused::Array => Wrong::ArrayCrosses,
            CrossingRefused::Promoted => Wrong::Promoted,
        };
        let at = match place {
            CrossingPlace::Parameter(number) => {
                let (_, term, context) = parameters[number];
                reading.at(term, context)
            }
            CrossingPlace::Result => reading.at(result, context),
        };
        return Err(world.fault(at, wrong));
    }
    Ok(CrossesAs(Some(world.prototypes.intern(prototype))))
}
