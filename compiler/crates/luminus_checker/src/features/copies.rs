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
//! program gives (`Bound::Constant`). There a layout stuck only at
//! such variables waits for the copies, which give them values; what the
//! checker computes was judged where the term was checked
//! (`constants.rs`), so only the copies it reaches and the layouts are
//! asked. A copy it reaches that does not stand is `CopyFails` at the
//! call that demanded it, in the member the block holds.
//!
//! **The reading** walks the parts of the body that run, as evaluation
//! reads them under the copy's values, on a stack (`Form::parts_as`
//! names the parts of any form the walk does not open):
//!
//! - a binder in the program, held `linear` or `free` at the copy (of a
//!   function that runs, a binding of a sequence), has a layout
//!   (`layout.rs`): laid out, or stuck only at instance binders not given,
//!   or at a call through one (`NoLayout`, LUS6002);
//! - at a copy, the argument of an instance binder at a call that runs,
//!   a `constant` binding and a call of a function the checker runs come
//!   to value forms (`compile_time::value_form`);
//! - a call of a definition that runs whose instance arguments are
//!   value forms naming no variable asks that copy;
//! - a call of a declared function erases at the copy no binder that is
//!   in the program as declared, and a `match` of several branches looks
//!   at no binder of the definition the copy erases (`CopyFails`,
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

use luminus_rules::{Feature, Question, Refusal, ValueId, ask, rule};
use luminus_structures::Id;
use luminus_terms::{
    BranchForm, Class, Declaration, Ends, Form, Kind, Kinded, Member, Read, Role,
    SequenceStatement, Stating, Term,
};

use crate::World;
use crate::compile_time::{chosen_type, value_form};
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::answers::{Hold, hold_of};
use crate::values::{Closure, Elimination, Global, Head, Instance, Node, Source, Spine, Value};
use crate::waiting::ask_wanted;
use crate::world::{Asked, Context, Standing, Variable, Wrong};

pub struct Copies;
impl Feature for Copies {}

/// Whether a copy stands: the value of a definition that runs at its
/// instance arguments, each other binder the variable of its level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Copied(Value);

impl luminus_rules::Value for Copied {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.0.word()))
    }
    fn of(id: ValueId) -> Copied {
        Copied(Value(
            Id::from_word(id.0 as u32).expect("a handle of a copy asked"),
        ))
    }
}

impl Question for Copied {
    type Answer = ();
    type Owner = Copies;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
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
        head: Head::Global(global, instance),
        spine: store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
    })
}

/// The body of a definition whose value is a function that runs.
fn runs(world: &World<'_>, global: Global) -> Option<Term> {
    let block = world.source(global.source);
    let Some(Declaration::Definition { body, .. }) = block.declaration(global.member) else {
        return None;
    };
    matches!(
        block.form(body),
        Form::Function {
            kind: Kinded::Is(Kind::Runs),
            ..
        }
    )
    .then_some(body)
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
}

impl Reading {
    /// The question a fault of `term`, read in `context`, is placed at.
    fn at(self, world: &World<'_>, term: Term, context: Context) -> Asked {
        Asked {
            term,
            context,
            expected: None,
            member: self.member,
            clock: world.whole_clock(),
            standing: Standing::Runs,
        }
    }

    /// The value of `term` in `context`.
    fn evaluate(
        self,
        here: Here<'_, '_>,
        budget: &mut Budget,
        context: Context,
        term: Term,
    ) -> Result<Value, Refusal> {
        let environment = here.world.environment(context);
        here.reader_in(context)
            .evaluate(
                &mut budget.work(),
                self.source,
                self.instance,
                environment,
                term,
            )
            .map_err(|wrong| here.refuse(wrong))
    }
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

/// Refuses a type of a binder in the program, read in `context` where
/// `asked` is, with no layout: stuck at anything but variables the
/// context says are closed. The layout is asked as its question.
#[rule]
fn laid_out<'b>(
    asked: Asked,
    (context, type_): (Context, Value),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let here = Here::new(world, asked);
    let refuse = move |wrong| here.refuse(wrong);
    let Some(call) = world
        .rules
        .as_ref()
        .ok()
        .and_then(|rules| rules.stated(Stating::Layout, None))
    else {
        return Ok(());
    };
    let reader = here.reader_in(context);
    let mut budget = Budget::new();
    loop {
        let (laid, wanted) = {
            let mut work = budget.work();
            let laid = reader.has_layout(&mut work, call, type_);
            (laid, work.wanted().to_vec())
        };
        if laid.map_err(refuse)? {
            return Ok(());
        }
        if wanted.is_empty() {
            break;
        }
        ask_wanted(Some(asked), wanted, world).await?;
    }
    // A call through an instance binder, as `F(n)`, is read again in each
    // copy, where `F` is known.
    let head = reader
        .weak_head(&mut budget.work(), type_)
        .map_err(refuse)?;
    let through = match world.store.node(head) {
        Node::Waits {
            head: Head::Variable(level),
            ..
        } => world
            .closed_variable(&mut budget.work(), context, level)
            .map_err(refuse)?,
        _ => false,
    };
    let names = world.named(&mut budget.work(), type_).map_err(refuse)?;
    let waits = through
        || !names.is_empty()
            && world
                .all_closed(&mut budget.work(), context, names)
                .map_err(refuse)?;
    match waits {
        true => Ok(()),
        false => Err(refuse(Wrong::NoLayout)),
    }
}

/// The copy of `global` at `arguments` stands.
#[rule]
pub(crate) fn copied<'b>(question: Copied, world: &World<'b>) -> Result<(), Refusal> {
    let store = &world.store;
    let Node::Waits {
        head: Head::Global(global, instance),
        spine,
    } = store.node(question.0)
    else {
        return Err(world.block_fault(None, Wrong::Malformed));
    };
    let arguments = match store.eliminations(spine)[..] {
        [Elimination::Apply(arguments)] => store.list(arguments).to_vec(),
        _ => return Err(world.block_fault(None, Wrong::Malformed)),
    };
    let Some(body) = runs(world, global) else {
        return Ok(());
    };
    let block = world.source(global.source);
    let Form::Function {
        binders,
        body: inside,
        ..
    } = block.form(body)
    else {
        return Err(world.block_fault(None, Wrong::Malformed));
    };
    let own = global.source == Source::Work
        && arguments
            .iter()
            .enumerate()
            .all(|(level, &argument)| argument == store.variable(level as u32));
    let reading = Reading {
        source: global.source,
        instance,
        // A fault of a copy of another block is placed again at the call
        // that demanded it.
        member: match global.source {
            Source::Work => global.member,
            Source::Imported(_) => Member::of_index(0),
        },
    };
    let mut budget = Budget::new();
    // The binders, each at the copy and as declared, where its class may
    // differ: the levels the copy erases.
    let mut context = Context::EMPTY;
    let mut declared = Context::EMPTY;
    let mut erased: Vec<u32> = Vec::new();
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let here = Here::new(world, reading.at(world, binder.type_, context));
        let type_ = reading.evaluate(here, &mut budget, context, binder.type_)?;
        let declared_type = reading.evaluate(here, &mut budget, declared, binder.type_)?;
        let chosen = chosen_type(here.reader_in(context), &mut budget.work(), type_)
            .map_err(|wrong| here.refuse(wrong))?;
        if binder.constant || chosen {
            let argument = arguments.get(index).copied();
            let given = argument.filter(|&argument| argument != store.variable(index as u32));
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
            laid_out(here.asked, (context, type_), world).await?;
        } else if !own {
            let as_declared = hold_of(
                here.asked,
                (declared_type, declared, binder.mark, Standing::Runs),
                world,
            )
            .await?;
            if in_program(as_declared) {
                erased.push(index as u32);
            }
        }
        context = world.bind(context, type_, None);
        declared = world.bind(declared, declared_type, None);
    }
    let mut parts: Vec<(Term, Context)> = vec![(inside, context)];
    while let Some((term, context)) = parts.pop() {
        let here = Here::new(world, reading.at(world, term, context));
        budget.work().step().map_err(|wrong| here.refuse(wrong))?;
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
                for index in 0..binders.len() {
                    let binder = binders.get(index);
                    let here = Here::new(world, reading.at(world, binder.type_, inner));
                    let type_ = reading.evaluate(here, &mut budget, inner, binder.type_)?;
                    let hold = hold_of(
                        here.asked,
                        (type_, inner, binder.mark, Standing::Runs),
                        world,
                    )
                    .await?;
                    if in_program(hold) {
                        laid_out(here.asked, (inner, type_), world).await?;
                    }
                    inner = world.bind(inner, type_, None);
                }
                parts.push((body, inner));
            }
            Form::Application {
                function,
                arguments,
            } => {
                if !matches!(block.form(function), Form::Mention(..) | Form::Variable(_)) {
                    parts.push((function, context));
                }
                let reader = here.reader_in(context);
                let refuse = |wrong| here.refuse(wrong);
                // The definition the callee names, as written: its head
                // opened would be the function it is.
                let written = reading.evaluate(here, &mut budget, context, function)?;
                let callee = reader
                    .weak_head(&mut budget.work(), written)
                    .map_err(refuse)?;
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments.iter() {
                    values.push(reading.evaluate(here, &mut budget, context, argument)?);
                }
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
                let type_ = match (store.node(callee), named) {
                    (_, Some((global, instance))) => {
                        let declared = reader
                            .declared_type(&mut budget.work(), global, instance)
                            .map_err(refuse)?;
                        let declared = reader
                            .weak_head(&mut budget.work(), declared)
                            .map_err(refuse)?;
                        match store.node(declared) {
                            Node::FunctionType { kind, closure } => Some((kind, closure)),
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
                                let type_ = reader
                                    .weak_head(&mut budget.work(), type_)
                                    .map_err(refuse)?;
                                match store.node(type_) {
                                    Node::FunctionType { kind, closure } => Some((kind, closure)),
                                    _ => None,
                                }
                            }
                            None => None,
                        }
                    }
                    (Node::Function { kind, closure }, None) => Some((kind, closure)),
                    _ => None,
                };
                // A callee whose binders are not known: what it is given
                // is walked as code.
                let Some((kind, closure)) = type_ else {
                    parts.extend(arguments.iter().map(|argument| (argument, context)));
                    continue;
                };
                match kind {
                    Kind::Runs => {}
                    // A call of a function the checker runs is computed.
                    Kind::Checked => {
                        if !own {
                            let call = reading.evaluate(here, &mut budget, context, term)?;
                            value_form(here.reader(), &mut budget, call, None)
                                .map_err(|wrong| here.refuse(wrong))?;
                        }
                        continue;
                    }
                    // A call of an erased or a tracked function is no code.
                    Kind::Erased | Kind::Tracked => continue,
                }
                let count = reader.binders(closure);
                let mut instances: Vec<Option<Value>> = Vec::with_capacity(values.len());
                let written: Vec<Term> = arguments.iter().collect();
                for index in 0..written.len() {
                    let argument = written[index];
                    if index >= count {
                        parts.push((argument, context));
                        continue;
                    }
                    let here = Here::new(world, reading.at(world, argument, context));
                    let type_ = reader
                        .binder_type(&mut budget.work(), closure, &values[..index])
                        .map_err(|wrong| here.refuse(wrong))?;
                    let (key, mark) = binder_of(world, closure, index);
                    let chosen = key
                        || chosen_type(reader, &mut budget.work(), type_)
                            .map_err(|wrong| here.refuse(wrong))?;
                    if chosen {
                        if !own {
                            value_form(here.reader(), &mut budget, values[index], Some(type_))
                                .map_err(|wrong| here.refuse(wrong))?;
                        }
                        instances.push(Some(values[index]));
                        continue;
                    }
                    instances.push(None);
                    let hold =
                        hold_of(here.asked, (type_, context, mark, Standing::Runs), world).await?;
                    if in_program(hold) {
                        parts.push((argument, context));
                    }
                }
                let Some(named) = named else {
                    continue;
                };
                let declaration = world.source(named.0.source).declaration(named.0.member);
                match declaration {
                    Some(Declaration::Definition { .. })
                        if instances.iter().any(Option::is_some)
                            && runs(world, named.0).is_some() =>
                    {
                        // Instance arguments that name a variable wait
                        // for the copies of this definition.
                        let mut known = true;
                        for value in instances.iter().flatten() {
                            let names = world
                                .named(&mut budget.work(), *value)
                                .map_err(|wrong| here.refuse(wrong))?;
                            known &= names.is_empty();
                        }
                        if !known {
                            continue;
                        }
                        let given: Vec<Value> = instances
                            .iter()
                            .enumerate()
                            .map(|(level, value)| {
                                value.unwrap_or_else(|| store.variable(level as u32))
                            })
                            .collect();
                        let copy = Copied(copy_of(world, named, &given));
                        ask(copy)
                            .await
                            .map_err(|refusal| match world.fault_of(refusal) {
                                Some(_) => here.refuse(Wrong::CopyFails),
                                None => refusal,
                            })?;
                    }
                    // A declared function erases at the copy no binder in
                    // the program as declared.
                    Some(Declaration::External { .. }) if !own => {
                        let mut as_declared = Context::EMPTY;
                        let mut variables = Vec::new();
                        let given = values.len().min(count);
                        for index in 0..given {
                            let (_, mark) = binder_of(world, closure, index);
                            let at_copy = reader
                                .binder_type(&mut budget.work(), closure, &values[..index])
                                .map_err(|wrong| here.refuse(wrong))?;
                            let declared_type = here
                                .reader_in(as_declared)
                                .binder_type(&mut budget.work(), closure, &variables)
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
                                    return Err(here.refuse(Wrong::CopyFails));
                                }
                            }
                            variables.push(store.variable(index as u32));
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
                parts.push((scrutinee, context));
                let reader = here.reader_in(context);
                let refuse = |wrong| here.refuse(wrong);
                let value = reading.evaluate(here, &mut budget, context, scrutinee)?;
                let value = reader
                    .weak_head(&mut budget.work(), value)
                    .map_err(refuse)?;
                let arms = branches.len() + usize::from(default.is_some());
                if let Node::Waits {
                    head: Head::Variable(level),
                    spine,
                } = store.node(value)
                    && spine == Spine::NONE
                    && arms > 1
                    && erased.contains(&level)
                {
                    return Err(refuse(Wrong::CopyFails));
                }
                if let Some((constructor, _, arguments)) = reader.rigid_parts(value)
                    && let Some(Declaration::Constructor { number, .. }) = world
                        .source(constructor.source)
                        .declaration(constructor.member)
                {
                    if let Some(branch) = branches.get(number).or(default) {
                        let form = block.branch_form(branch);
                        parts.push((form.body, known_branch(world, context, &arguments, form)));
                    }
                    continue;
                }
                let names = world.named(&mut budget.work(), value).map_err(refuse)?;
                let closed = !names.is_empty()
                    && world
                        .all_closed(&mut budget.work(), context, names)
                        .map_err(refuse)?;
                for branch in branches.iter().map(|(_, branch)| branch).chain(default) {
                    let form = block.branch_form(branch);
                    let inner = bind_names(world, context, form.names.len(), &[], closed);
                    parts.push((form.body, inner));
                }
            }
            Form::Sequence { statements, result } => {
                let mut inner = context;
                let mut ended = false;
                // Read in order, from the end of a reversed list.
                let mut statements: Vec<SequenceStatement<'_>> = statements.iter().collect();
                statements.reverse();
                while let Some(statement) = statements.pop() {
                    let here = Here::new(world, reading.at(world, term, inner));
                    let refuse = |wrong| here.refuse(wrong);
                    let reader = here.reader_in(inner);
                    match statement {
                        SequenceStatement::Bind {
                            type_,
                            mark,
                            constant,
                            value,
                            ..
                        } => {
                            let here = Here::new(world, reading.at(world, type_, inner));
                            let declared = reading.evaluate(here, &mut budget, inner, type_)?;
                            let bound = reading.evaluate(here, &mut budget, inner, value)?;
                            if constant {
                                if !own {
                                    let at = Here::new(world, reading.at(world, value, inner));
                                    value_form(at.reader(), &mut budget, bound, Some(declared))
                                        .map_err(|wrong| at.refuse(wrong))?;
                                }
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
                                laid_out(here.asked, (inner, declared), world).await?;
                                parts.push((value, inner));
                            }
                            inner = world.bind(inner, declared, Some(bound));
                        }
                        SequenceStatement::Open { value, names } => {
                            parts.push((value, inner));
                            let opened = reading.evaluate(here, &mut budget, inner, value)?;
                            let mut fields = Vec::with_capacity(names.len());
                            for field in 0..names.len() {
                                fields.push(
                                    reader
                                        .project(&mut budget.work(), opened, field as u32)
                                        .map_err(refuse)?,
                                );
                            }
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
                            parts.push((value, inner));
                            let taken = reading.evaluate(here, &mut budget, inner, value)?;
                            let taken = reader
                                .weak_head(&mut budget.work(), taken)
                                .map_err(refuse)?;
                            let known =
                                reader
                                    .rigid_parts(taken)
                                    .and_then(|(global, _, arguments)| {
                                        match world.source(global.source).declaration(global.member)
                                        {
                                            Some(Declaration::Constructor { number, .. }) => {
                                                Some((number, arguments))
                                            }
                                            _ => None,
                                        }
                                    });
                            match known {
                                Some((number, arguments)) if number == constructor => {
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
                                        parts.push((
                                            form.body,
                                            known_branch(world, inner, &arguments, form),
                                        ));
                                    }
                                    ended = true;
                                    break;
                                }
                                None => {
                                    let named =
                                        world.named(&mut budget.work(), taken).map_err(refuse)?;
                                    let closed = !named.is_empty()
                                        && world
                                            .all_closed(&mut budget.work(), inner, named)
                                            .map_err(refuse)?;
                                    for branch in
                                        others.iter().map(|(_, branch)| branch).chain(default)
                                    {
                                        let form = block.branch_form(branch);
                                        let names =
                                            bind_names(world, inner, form.names.len(), &[], closed);
                                        parts.push((form.body, names));
                                    }
                                    inner = bind_names(world, inner, names.len(), &[], closed);
                                }
                            }
                        }
                        SequenceStatement::Join {
                            type_, value, ends, ..
                        } => {
                            let joined = reading.evaluate(here, &mut budget, inner, type_)?;
                            inner = world.bind(inner, joined, None);
                            parts.push((value, inner));
                            // A label: its parameters are names of the
                            // rest.
                            if let Ends::Rest(names) = ends {
                                let head = reader
                                    .weak_head(&mut budget.work(), joined)
                                    .map_err(refuse)?;
                                let closure = match store.node(head) {
                                    Node::FunctionType { closure, .. } => Some(closure),
                                    _ => None,
                                };
                                let mut variables = Vec::new();
                                for _ in 0..names.len() {
                                    let type_ = match closure {
                                        Some(closure)
                                            if variables.len() < reader.binders(closure) =>
                                        {
                                            Some(
                                                here.reader_in(inner)
                                                    .binder_type(
                                                        &mut budget.work(),
                                                        closure,
                                                        &variables,
                                                    )
                                                    .map_err(refuse)?,
                                            )
                                        }
                                        _ => None,
                                    };
                                    let level = world.depth(inner);
                                    inner = match type_ {
                                        Some(type_) => world.bind(inner, type_, None),
                                        None => bind_names(world, inner, 1, &[], false),
                                    };
                                    variables.push(store.variable(level));
                                }
                            }
                        }
                    }
                }
                if !ended {
                    parts.push((result, inner));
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
                parts.extend(running);
            }
        }
    }
    Ok(())
}

impl World<'_> {
    /// The own reading of `member` of the block in work, where it is a
    /// definition that runs.
    pub(crate) fn own_copy(&self, member: Member) -> Option<Copied> {
        let global = Global {
            source: Source::Work,
            member,
        };
        let body = runs(self, global)?;
        let Form::Function { binders, .. } = self.block.form(body) else {
            return None;
        };
        let arguments: Vec<Value> = (0..binders.len() as u32)
            .map(|level| self.store.variable(level))
            .collect();
        Some(Copied(copy_of(self, (global, Instance::OWN), &arguments)))
    }
}
