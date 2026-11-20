//! Constants and keys (`language/values.md`, Constants and keys): what is
//! chosen at compile time belongs to a definition.
//!
//! A key is a binder written `constant T` of a function type, and of a
//! function where its type has one (`KeyOutOfPlace` otherwise, and on a
//! binder of a tuple type). Chosen at compile time are a key, and a
//! binder of a function that runs whose type is a sort or a family of
//! types, a function type whose result is a sort (`chosen`). They stand
//! only on the function that is the whole value of a definition: a
//! definition is compiled once per value of them, and a lambda is not.
//! The type of a key names no binder before it that runs: a binder that
//! is no key, is not chosen at compile time and whose type, under its
//! mark, is of no class `ghost`. Naming is read off the term as written
//! (`computation::parameters_named`).
//!
//! A join point is where paths meet: the end of a `match` on a subject
//! the checker does not compute, since one it computes takes its branch
//! and meets nothing, or the head of a loop, where a turn reads what the
//! turns after it write. A key of one is a constant written on a path the
//! checker does not decide, and stops there (`UndecidedPath`).
//!
//! Time: for each binder of a function type that has a key, one walk of
//! its type's term where it is a key, and otherwise the weak head of its
//! type and of a family's result and the question of its class; for each
//! binder of a function, the same weak heads. Space: a
//! flag for each binder of a function type.

use luminus_rules::Refusal;
use luminus_terms::{Binders, Class, Form, Kind, Read};

use crate::computation::parameters_named;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::properties::class::TypeClass;
use crate::values::{Closure, Node, Value};
use crate::world::{Context, Wrong};

/// Whether a binder of `type_`, read in `context`, is chosen at compile
/// time where its function runs: its type is a sort, or a function type
/// whose result is one.
pub(crate) fn chosen(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: Context,
    type_: Value,
) -> Result<bool, Refusal> {
    let world = here.world;
    let reader = here.reader_in(context);
    let refuse = |wrong| here.refuse(wrong);
    let head = reader
        .weak_head(&mut budget.work(), type_)
        .map_err(refuse)?;
    match world.store.node(head) {
        Node::Sort { .. } => Ok(true),
        Node::FunctionType { closure, .. } => {
            let depth = world.depth(context);
            let variables: Vec<Value> = (0..reader.binders(closure) as u32)
                .map(|index| world.store.variable(depth + index))
                .collect();
            let result = reader
                .result(&mut budget.work(), closure, &variables)
                .map_err(refuse)?;
            let result = reader
                .weak_head(&mut budget.work(), result)
                .map_err(refuse)?;
            Ok(matches!(world.store.node(result), Node::Sort { .. }))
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
/// only on the whole value of a definition (`whole`), of `kind`.
pub(crate) fn function_binder(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (written, asked): (bool, bool),
    (kind, whole): (Kind, bool),
    context: Context,
    type_: Value,
) -> Result<(), Refusal> {
    if written != asked {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    if whole {
        return Ok(());
    }
    if written || (kind == Kind::Runs && chosen(here, budget, context, type_)?) {
        return Err(here.refuse(Wrong::KeyOutOfPlace));
    }
    Ok(())
}

/// Refuses a key of the join point whose type's closure is `closure`.
pub(crate) fn meets_without_key(here: Here<'_, '_>, closure: Closure) -> Result<(), Refusal> {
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
