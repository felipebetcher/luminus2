//! Constants and keys (`language/values.md`, Constants and keys): what is
//! chosen at compile time belongs to a definition, and what the checker
//! computes is closed and comes to a value form.
//!
//! **Where it stands.** A key is a binder written `constant T` of a
//! function type, and of a function where its type has one
//! (`KeyOutOfPlace` otherwise, and on a binder of a tuple type). Chosen
//! at compile time are a key, and a binder of a function that runs whose
//! type is a sort or a family of types, a function type whose result is
//! a sort (`chosen`). They, and a result `constant U`, which makes a
//! function the checker runs, stand only on the function that is the
//! whole value of a definition: a definition is compiled once per value
//! of them, and a lambda is not. The type of a key names no binder before
//! it that runs: a binder that is no key, is not chosen at compile time
//! and whose type, under its mark, is of no class `ghost`. Naming is read
//! off the term as written (`computation::parameters_named`).
//!
//! **What the checker computes** (`computed`): a `constant` binding, the
//! argument of a key at a call that is compiled (of a function that runs
//! or of a constructor, standing where code runs), and a call of a
//! function the checker runs, with its arguments in the program. Such a
//! part is closed: asked where code runs, what it uses mentions no
//! variable of the program bound outside it (`NotClosed`). A variable of
//! the program is one the context does not say is a constant (`Bound`: a
//! key, a binder chosen at compile time or of a function the checker
//! runs, a constant), that is bound to no closed value, that is no
//! piece of a closed one by what a branch learned, and that its binder
//! does not hold `ghost`. This is the modal context of Davies and
//! Pfenning ("A modal analysis of staged computation", JACM 2001): the
//! term of `box M` is typed with the ordinary context emptied. Then its
//! value is read to a normal form, part by part (`value_form`): a
//! constructor with its fields in the program, a tuple, a number, a
//! function, a type, the name of a definition, a static address and an
//! address at an offset of value forms, read where every definition of
//! the block unfolds, as a copy is computed. What stops it is said: a branch
//! on a subject the checker does not compute (`UndecidedPath`), an
//! address of the checker's memory (`CheckerMemoryEscapes`), any other
//! variable or call (`Stuck`). A variable that is a constant of the
//! definition, and a call that names constants of it and nothing else
//! that varies, are computed in each copy, which gives them values.
//!
//! **Where paths meet.** The head of a loop, a join point that calls
//! itself by an order or `unbounded`, has no key: a turn reads it before
//! the turns that write it are read. A join point where the branches of
//! a `match` meet may have one, a key of the definition around it, and
//! the argument of it at a call inside a
//! branch on a subject the checker does not compute is a constant written
//! on a path it does not decide (`UndecidedPath`): a `match` the checker
//! computes takes its branch in each copy. A branch knows how many
//! variables were bound where the innermost such branch around it starts
//! (`World::branching`), so a call compares that with the join point's
//! name.
//!
//! Time: for each binder of a function type that has a key, one walk of
//! its type's term where it is a key, and otherwise the weak head of its
//! type and of a family's result and the question of its class; for each
//! binder of a function, the same weak heads. For a part the checker
//! computes, the question of it where code runs, one class question for
//! each variable of the program it uses, and the steps of its normal form,
//! one for each node. Space: a flag for each binder of a function type,
//! and a stack of the parts of a value still to read.

use luminus_rules::{Refusal, ask, rule};
use luminus_terms::{Binders, Class, Declaration, Form, Kind, Known, Read};

use crate::World;
use crate::computation::parameters_named;
use crate::evaluate::{Budget, Reader, Work};
use crate::features::Here;
use crate::features::properties::class::TypeClass;
use crate::features::termination::taken_from;
use crate::features::uses::{Hold, Standing, hold_of};
use crate::values::{Closure, Elimination, Environment, Global, Head, Instance, Node, Value};
use crate::world::{Asked, Bound, Context, Wrong};

/// Whether a binder of `type_`, read in `context`, is chosen at compile
/// time where its function runs (`chosen_type`).
pub(crate) fn chosen(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: Context,
    type_: Value,
) -> Result<bool, Refusal> {
    chosen_type(here.reader_in(context), &mut budget.work(), type_)
        .map_err(|wrong| here.refuse(wrong))
}

/// Whether a binder of `type_`, read by `reader`, is chosen at compile
/// time where its function runs: its type is a sort, or a function type
/// whose result is one.
pub(crate) fn chosen_type(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<bool, Wrong> {
    let store = reader.store();
    let head = reader.weak_head(work, type_)?;
    match store.node(head) {
        Node::Sort { .. } => Ok(true),
        Node::FunctionType { closure, .. } => {
            let variables: Vec<Value> = (0..reader.binders(closure) as u32)
                .map(|index| store.variable(reader.depth + index))
                .collect();
            let result = reader.result(work, closure, &variables)?;
            let result = reader.weak_head(work, result)?;
            Ok(matches!(store.node(result), Node::Sort { .. }))
        }
        _ => Ok(false),
    }
}

/// What a function type's binders before the one in work are: whether
/// each runs, which the type of a key may not name.
#[derive(Clone, Default)]
pub(crate) struct Running(Vec<bool>);

impl Running {
    /// Notes whether the next binder runs.
    pub(crate) fn note(&mut self, runs: bool) {
        self.0.push(runs);
    }

    /// Refuses the binder `index` of `binders`, a key, where its type
    /// names a binder before it that runs.
    pub(crate) fn key(
        &self,
        here: Here<'_, '_>,
        (binders, index): (Binders<'_>, usize),
    ) -> Result<(), Refusal> {
        let named = parameters_named(here.world.block, binders.get(index).type_, index as u32);
        match named
            .iter()
            .zip(&self.0)
            .any(|(named, runs)| *named && *runs)
        {
            true => Err(here.refuse(Wrong::KeyOutOfPlace)),
            false => Ok(()),
        }
    }
}

/// Whether a binder of a type of `class`, held at `mark`, runs: its
/// values exist where code runs, or it is counted.
pub(crate) fn runs(class: TypeClass, mark: Option<Class>) -> bool {
    class.marked(mark) != TypeClass::GHOST
}

/// Refuses a function the checker runs, of `kind`, that is not the
/// whole value of a definition (`whole`): its result `constant U` is
/// chosen where a definition is compiled.
pub(crate) fn function_kind(here: Here<'_, '_>, kind: Kind, whole: bool) -> Result<(), Refusal> {
    match kind == Kind::Checked && !whole {
        true => Err(here.refuse(Wrong::KeyOutOfPlace)),
        false => Ok(()),
    }
}

/// Checks a binder of a function, written a key where `written`, against
/// the binder of its type, a key where `asked`, of `type_` read in
/// `context`: the two agree, and what is chosen at compile time stands
/// only on the whole value of a definition (`whole`), of `kind`. Says
/// whether the binder is closed: a key, a binder chosen at compile time,
/// or one of a function the checker runs.
pub(crate) fn function_binder(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (written, asked): (bool, bool),
    (kind, whole): (Kind, bool),
    context: Context,
    type_: Value,
) -> Result<bool, Refusal> {
    if written != asked {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    let chosen = kind == Kind::Runs && chosen(here, budget, context, type_)?;
    if !whole && (written || chosen) {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    Ok(written || chosen || kind == Kind::Checked)
}

/// Refuses a key of the join point whose type's closure is `closure`,
/// which calls itself.
pub(crate) fn loop_without_key(here: Here<'_, '_>, closure: Closure) -> Result<(), Refusal> {
    let world = here.world;
    let keyed = match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } => {
            (0..binders.len()).any(|index| binders.get(index).constant)
        }
        _ => false,
    };
    match keyed {
        true => Err(here.refuse(Wrong::UndecidedPath)),
        false => Ok(()),
    }
}

/// Refuses the argument of a key of the join point named at `level`,
/// given where this question stands, inside a branch on a subject the
/// checker does not compute that starts after the join point.
pub(crate) fn decided_since(here: Here<'_, '_>, level: u32) -> Result<(), Refusal> {
    match here.world.undecided(here.asked.context) {
        Some(depth) if depth > level => Err(here.refuse(Wrong::UndecidedPath)),
        _ => Ok(()),
    }
}

impl World<'_> {
    /// Whether the variable of `level`, read in `context`, is no variable
    /// of the program: the context says it is a constant (`Bound`), it
    /// is bound to a value whose every variable is closed, or it is a
    /// piece of a closed one by what the branches around learned.
    pub(crate) fn closed_variable(
        &self,
        work: &mut Work<'_>,
        context: Context,
        level: u32,
    ) -> Result<bool, Wrong> {
        work.nested(|work| {
            work.step()?;
            let Some(node) = self.variable_node(context, level) else {
                return Ok(false);
            };
            if node.variable.bound == Bound::Constant {
                return Ok(true);
            }
            let value = self
                .store
                .lookup(node.environment, 0)
                .ok_or(Wrong::Malformed)?;
            if value != self.store.variable(level) {
                for name in self.named(work, value)? {
                    if !self.closed_variable(work, context, name)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            for whole in taken_from(self, self.refinements(context), level) {
                if self.closed_variable(work, context, whole)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })
    }

    /// Whether every variable of `levels`, read in `context`, is closed.
    pub(crate) fn all_closed(
        &self,
        work: &mut Work<'_>,
        context: Context,
        levels: impl IntoIterator<Item = u32>,
    ) -> Result<bool, Wrong> {
        for level in levels {
            if !self.closed_variable(work, context, level)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether the checker computes `value`, the subject of a branch, in each
/// copy: it comes to a constructor, or stops only at constants of the
/// definition.
pub(crate) fn decided(
    here: Here<'_, '_>,
    budget: &mut Budget,
    value: Value,
) -> Result<bool, Refusal> {
    let world = here.world;
    let refuse = |wrong| here.refuse(wrong);
    let reader = Reader {
        clock: world.whole_clock(),
        ..here.reader()
    };
    let value = reader
        .weak_head(&mut budget.work(), value)
        .map_err(refuse)?;
    if !matches!(world.store.node(value), Node::Waits { .. }) {
        return Ok(true);
    }
    let names = world.named(&mut budget.work(), value).map_err(refuse)?;
    Ok(!names.is_empty()
        && world
            .all_closed(&mut budget.work(), here.asked.context, names)
            .map_err(refuse)?)
}

/// Whether a variable of `type_` holds a value of the program: it is no
/// proof, which no value form holds.
fn in_program(here: Here<'_, '_>, budget: &mut Budget, type_: Value) -> Result<bool, Refusal> {
    let proposition = here
        .reader()
        .is_proposition(&mut budget.work(), type_)
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(!proposition)
}

/// What the checker computes, the part `asked` asks of: closed, and its
/// value a value form, or stopped only at constants of the definition.
#[rule]
pub(crate) fn computed<'b>(asked: Asked, world: &World<'b>) -> Result<(), Refusal> {
    let asked = Asked {
        standing: Standing::Runs,
        ..asked
    };
    let here = Here::new(world, asked);
    let typed = match asked.expected {
        Some(_) => ask(world.check(asked)).await?,
        None => ask(world.infer(asked)).await?,
    };
    let depth = world.depth(asked.context);
    let mut budget = Budget::new();
    for (level, site) in world.used_variables(world.answer(typed).uses) {
        if level >= depth
            || world
                .closed_variable(&mut budget.work(), asked.context, level)
                .map_err(|wrong| here.refuse(wrong))?
        {
            continue;
        }
        let Some(node) = world.variable_node(asked.context, level).copied() else {
            return Err(here.refuse(Wrong::Malformed));
        };
        let hold = hold_of(
            asked,
            (node.type_, asked.context, node.mark, Standing::Runs),
            world,
        )
        .await?;
        if hold != Hold::Ghost {
            return Err(world.fault(
                Asked {
                    term: site,
                    ..asked
                },
                Wrong::NotClosed,
            ));
        }
    }
    let value = here.evaluate(&mut budget, asked.context, asked.term)?;
    let type_ = world.answer(typed).type_;
    value_form(here, &mut budget, value, Some(type_))
}

/// Reads `value`, of `type_` where it is known, to a normal form part by
/// part: a value form, or stopped only at constants of the definition.
/// A loop over a stack of the parts still to read.
pub(crate) fn value_form(
    here: Here<'_, '_>,
    budget: &mut Budget,
    value: Value,
    type_: Option<Value>,
) -> Result<(), Refusal> {
    let world = here.world;
    let store = &world.store;
    let context = here.asked.context;
    let refuse = |wrong| here.refuse(wrong);
    // Every definition of the block unfolds: a copy is computed where the
    // block is whole.
    let reader = Reader {
        clock: world.whole_clock(),
        ..here.reader()
    };
    let mut stack = vec![(value, type_)];
    while let Some((value, type_)) = stack.pop() {
        budget.work().step().map_err(refuse)?;
        let value = reader
            .weak_head(&mut budget.work(), value)
            .map_err(refuse)?;
        match store.node(value) {
            Node::Sort { .. }
            | Node::FunctionType { .. }
            | Node::Function { .. }
            | Node::TupleType(_)
            | Node::Proof { .. }
            | Node::Ap { .. }
            | Node::Family(_)
            | Node::Natural { .. }
            | Node::Word { .. } => {}
            Node::Allocated { .. } => return Err(refuse(Wrong::CheckerMemoryEscapes)),
            Node::Offset { rest, .. } => stack.push((rest, None)),
            Node::Tuple(fields) => {
                let read = type_
                    .map(|type_| reader.read_type(&mut budget.work(), type_))
                    .transpose()
                    .map_err(refuse)?;
                let marks = match read {
                    Some(read) => match store.node(read) {
                        Node::TupleType(closure) => binder_marks(world, closure),
                        _ => Vec::new(),
                    },
                    None => Vec::new(),
                };
                for (index, &field) in store.list(fields).iter().enumerate() {
                    if !erased_mark(marks.get(index).copied().flatten()) {
                        stack.push((field, None));
                    }
                }
            }
            Node::Rigid {
                global, arguments, ..
            } => {
                let block = world.source(global.source);
                let arguments = store.list(arguments);
                match block.declaration(global.member) {
                    // A constructor holds its fields in the program, past
                    // its parameters, which are types.
                    Some(Declaration::Constructor { type_, former, .. }) => {
                        let parameters = match block.declaration(former) {
                            Some(Declaration::Former { parameters, .. }) => parameters as usize,
                            _ => return Err(refuse(Wrong::Malformed)),
                        };
                        let marks = match block.form(type_) {
                            Form::FunctionType { binders, .. } => (0..binders.len())
                                .map(|index| binders.get(index).mark)
                                .collect(),
                            _ => Vec::new(),
                        };
                        for (index, &argument) in arguments.iter().enumerate().skip(parameters) {
                            if !erased_mark(marks.get(index).copied().flatten()) {
                                stack.push((argument, None));
                            }
                        }
                    }
                    // A type is compared by its arguments.
                    _ => stack.extend(arguments.iter().map(|&argument| (argument, None))),
                }
            }
            Node::Waits { head, spine } => {
                let eliminations = store.eliminations(spine);
                if eliminations.is_empty() && matches!(head, Head::Global(..) | Head::Join(_)) {
                    // The name of a definition, or of a join point.
                    continue;
                }
                if let (Head::Global(global, instance), [Elimination::Apply(arguments), rest @ ..]) =
                    (head, eliminations.as_slice())
                    && value_form_call(reader, &mut budget.work(), (global, instance), rest)
                        .map_err(refuse)?
                {
                    stack.extend(store.list(*arguments).iter().map(|&part| (part, None)));
                    continue;
                }
                // A proof nothing reads.
                if let Head::Variable(level) = head
                    && let Some(node) = world.variable_node(context, level)
                    && !in_program(here, budget, node.type_)?
                {
                    continue;
                }
                // What each copy computes: it names constants of the
                // definition, and nothing else that varies.
                let names = world.named(&mut budget.work(), value).map_err(refuse)?;
                let constants = !names.is_empty()
                    && world
                        .all_closed(&mut budget.work(), context, names)
                        .map_err(refuse)?;
                if constants && !matches!(head, Head::Join(_) | Head::Cast(_)) {
                    continue;
                }
                let branches = eliminations.iter().any(|elimination| {
                    matches!(elimination, Elimination::Match(_) | Elimination::Take(_))
                });
                return Err(refuse(match branches {
                    true => Wrong::UndecidedPath,
                    false => Wrong::Stuck,
                }));
            }
        }
    }
    Ok(())
}

/// Whether a call of `global` at value forms, with `rest` after it, is a
/// value form: a proof of a lemma, which nothing reads; a float literal,
/// the bits of a word read as a float, and a field of it; a static
/// address, or an address at an offset, and the address of a field inside
/// it; a declared function that gives a type, which is compared by its
/// arguments.
fn value_form_call(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    (global, instance): (Global, Instance),
    rest: &[Elimination],
) -> Result<bool, Wrong> {
    let world = reader.world;
    let block = world.source(global.source);
    if block.gives_proof(global.member) {
        return Ok(true);
    }
    Ok(match reader.known(global) {
        Some(Known::FromBits { .. }) => rest
            .iter()
            .all(|elimination| matches!(elimination, Elimination::Project(_))),
        Some(Known::StaticAddress | Known::AddressAtOffset) => rest
            .iter()
            .all(|elimination| matches!(elimination, Elimination::Field { .. })),
        _ => {
            rest.is_empty()
                && matches!(
                    block.declaration(global.member),
                    Some(Declaration::External { .. })
                )
                && {
                    let Some(declaration) = reader.declaration(global) else {
                        return Ok(false);
                    };
                    let type_ = reader.evaluate(
                        work,
                        global.source,
                        instance,
                        Environment::EMPTY,
                        declaration.type_(),
                    )?;
                    matches!(
                        world.store.node(reader.weak_head(work, type_)?),
                        Node::FunctionType { .. }
                    ) && chosen_type(reader, work, type_)?
                }
        }
    })
}

/// The mark written on each binder of the tuple type or function type of
/// `closure`.
fn binder_marks(world: &World<'_>, closure: Closure) -> Vec<Option<Class>> {
    match world.source(closure.source).form(closure.term) {
        Form::TupleType { binders } | Form::FunctionType { binders, .. } => (0..binders.len())
            .map(|index| binders.get(index).mark)
            .collect(),
        _ => Vec::new(),
    }
}

/// Whether a field written with `mark` is dropped from a value form.
fn erased_mark(mark: Option<Class>) -> bool {
    matches!(mark, Some(Class::Ghost | Class::Proposition))
}
