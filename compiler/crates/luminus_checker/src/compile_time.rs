//! What is chosen at compile time, read off values (`language/values.md`,
//! Constants and keys): whether a binder's type is chosen at compile time
//! (`chosen_type`), whether a variable is no variable of the program
//! (`World::closed_variable`), whether the subject of a branch is
//! computed in each copy of the definition (`decided`), and the normal
//! form a part the checker computes comes to (`value_form`). The rules
//! that read them are those of each construct a key or a constant is
//! written on (`features/functions.rs`, `features/sequences.rs`) and the
//! question of what the checker computes (`features/constants.rs`).
//!
//! **What stops a value form** is said: a branch on a subject the checker
//! does not compute (`UndecidedPath`), an address of the checker's memory
//! (`CheckerMemoryEscapes`), any other variable or call (`Stuck`). A
//! variable that is a constant of the definition, and a call that names
//! constants of it and nothing else that varies, are computed in each
//! copy, which gives them values.
//!
//! Time: for a binder, the weak head of its type and of a family's
//! result; for a variable, its value's names and the refinements that
//! take it apart, read again for each path of the walk that reaches it,
//! and none twice on one path; for a value form, one step for each node
//! read. Space: a stack of the parts of a value still to read, and the
//! variables on the path of the walk.

use luminus_terms::{Class, Declaration, Form, Known};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{Elimination, Environment, Global, Head, Instance, Node, Value};
use crate::world::{Bound, Clock, Context, Wrong};
use luminus_rules::{Chain, InRun, Region, waits};

/// Whether a binder of `type_`, read by `reader`, is chosen at compile
/// time where its function runs: its type is a sort, or a function type
/// whose result is one.
#[waits]
pub(crate) fn chosen_type<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<bool, Wrong> {
    let store = reader.store();
    let head = reader.weak_head(type_).await?;
    match store.node(head) {
        Node::Sort { .. } => Ok(true),
        Node::FunctionType { closure, .. } => {
            let variables = reader.freeze_each(
                (0..reader.binders(closure) as u32)
                    .map(|index| store.variable(reader.depth + index)),
            );
            let result = reader.result(closure, variables).await?;
            let result = reader.weak_head(result).await?;
            Ok(matches!(store.node(result), Node::Sort { .. }))
        }
        _ => Ok(false),
    }
}

impl World<'_> {
    /// Whether the variable of `level`, read in `context`, is no variable
    /// of the program: the context says it is a constant (`Bound`), it
    /// is bound to a value whose every variable is closed, or it is a
    /// piece of a closed one by what the branches around learned. What it
    /// keeps across waits is frozen in `region`.
    #[waits]
    pub(crate) fn closed_variable<'w>(
        &'w self,
        region: Region<'w>,
        clock: Clock,
        context: Context,
        level: u32,
    ) -> Result<bool, Wrong> {
        self.closed_on_path(region, clock, context, level, Chain::EMPTY)
            .await
    }

    /// `closed_variable` of `level`, asked on the way to whether each of
    /// `path` is closed. Closed is the least answer the three ways give:
    /// a variable whose value names a piece of it, as one opened into
    /// names is (`open_statement`), is not closed by that piece alone.
    /// So a variable met again on the path that asks it is answered no:
    /// a derivation that it is closed never rests on itself.
    #[waits]
    fn closed_on_path<'w>(
        &'w self,
        region: Region<'w>,
        clock: Clock,
        context: Context,
        level: u32,
        path: Chain<'w, u32>,
    ) -> Result<bool, Wrong> {
        if path.last_first().any(|asked| asked == level) {
            return Ok(false);
        }
        let path = path.with(region, level);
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
        let read = self
            .reader_in(region, clock, context)
            .holes_read(value)
            .await?;
        if self.store.variable_level(read) != Some(level) {
            let names = region.freeze(&self.named(value).await?);
            for &name in names {
                if !self
                    .closed_on_path(region, clock, context, name, path)
                    .await?
                {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let wholes = self
            .reader_in(region, clock, context)
            .taken_from(level)
            .await?;
        for &whole in wholes {
            if self
                .closed_on_path(region, clock, context, whole, path)
                .await?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether every variable of `levels`, read in `context`, is closed.
    #[waits]
    pub(crate) fn all_closed<'w>(
        &'w self,
        region: Region<'w>,
        clock: Clock,
        context: Context,
        levels: &'w [u32],
    ) -> Result<bool, Wrong> {
        for &level in levels {
            if !self.closed_variable(region, clock, context, level).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether the checker computes `value`, the subject of a branch read by
/// `reader`, in each copy: it comes to a constructor, or stops only at
/// constants of the definition. It is read at the reader's clock, as
/// everything its member's check reads: a call of a definition of the
/// member's own cycle is read as written there (`language/syntax.md`,
/// When a definition unfolds).
#[waits]
pub(crate) fn decided<'w, 'b>(reader: Reader<'w, 'b>, value: Value) -> Result<bool, Wrong> {
    let world = reader.world;
    let value = reader.weak_head(value).await?;
    if !matches!(world.store.node(value), Node::Waits { .. }) {
        return Ok(true);
    }
    let names = reader.freeze(&world.named(value.value()).await?);
    Ok(!names.is_empty()
        && world
            .all_closed(reader.region, reader.clock, reader.context, names)
            .await?)
}

/// Reads `value`, of `type_` where it is known, to a normal form part by
/// part: a value form, or stopped only at constants of the definition.
/// A loop over a stack of the parts still to read.
#[waits]
pub(crate) fn value_form<'w, 'b>(
    reader: Reader<'w, 'b>,
    value: Value,
    type_: Option<Value>,
) -> Result<(), Wrong> {
    let world = reader.world;
    let store = &world.store;
    let context = reader.context;
    // A copy is computed where the block is whole: the reader is the
    // block's end's, or a copy's (`copies.rs`).
    let mut stack = Chain::EMPTY.with(reader, (value, type_));
    while let Some(((value, type_), rest)) = stack.pop() {
        stack = rest;
        let value = reader.weak_head(value).await?;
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
            Node::Allocated { .. } => return Err(Wrong::CheckerMemoryEscapes),
            Node::Offset { rest, .. } => stack = stack.with(reader, (rest, None)),
            Node::Tuple(fields) => {
                let read = match type_ {
                    Some(type_) => Some(reader.read_type(type_).await?),
                    None => None,
                };
                let marks = match read {
                    Some(read) => match store.node(read) {
                        Node::TupleType(closure) => world.binder_marks(closure),
                        _ => Vec::new(),
                    },
                    None => Vec::new(),
                };
                for (index, &field) in store.list(fields).iter().enumerate() {
                    if !erased_mark(marks.get(index).copied().flatten()) {
                        stack = stack.with(reader, (field, None));
                    }
                }
            }
            Node::Rigid {
                global, arguments, ..
            } => {
                let block = world.source(global.source);
                let arguments = store.list(arguments);
                match reader.declaration_whole(global).await? {
                    // A constructor holds its fields in the program, past
                    // its parameters, which are types.
                    Some((Declaration::Constructor { type_, former, .. }, _)) => {
                        let former = Global {
                            source: global.source,
                            member: former,
                        };
                        let parameters = match reader.declaration_whole(former).await? {
                            Some((Declaration::Former { parameters, .. }, _)) => {
                                parameters as usize
                            }
                            _ => return Err(Wrong::Malformed),
                        };
                        let marks = match block.form(type_) {
                            Form::FunctionType { binders, .. } => (0..binders.len())
                                .map(|index| binders.get(index).mark)
                                .collect(),
                            _ => Vec::new(),
                        };
                        for (index, &argument) in arguments.iter().enumerate().skip(parameters) {
                            if !erased_mark(marks.get(index).copied().flatten()) {
                                stack = stack.with(reader, (argument, None));
                            }
                        }
                    }
                    // A type is compared by its arguments.
                    _ => {
                        for &argument in arguments {
                            stack = stack.with(reader, (argument, None));
                        }
                    }
                }
            }
            Node::Waits { head, spine } => {
                let eliminations = reader.freeze(&store.eliminations(spine));
                if eliminations.is_empty() && matches!(head, Head::Global(..) | Head::Join(_)) {
                    // The name of a definition, or of a join point.
                    continue;
                }
                let call = match (head, eliminations) {
                    (
                        Head::Global(global, instance),
                        [Elimination::Apply(arguments), rest @ ..],
                    ) => Some((global, instance, *arguments, rest)),
                    _ => None,
                };
                if let Some((global, instance, arguments, rest)) = call
                    && value_form_call(reader, (global, instance), rest).await?
                {
                    for &part in store.list(arguments) {
                        stack = stack.with(reader, (part, None));
                    }
                    continue;
                }
                // A proof nothing reads.
                if let Head::Variable(level) = head
                    && let Some(node) = world.variable_node(context, level)
                    && reader.is_proposition(node.type_).await?
                {
                    continue;
                }
                // What each copy computes: it names constants of the
                // definition, and nothing else that varies.
                let names = reader.freeze(&world.named(value.value()).await?);
                let constants = !names.is_empty()
                    && world
                        .all_closed(reader.region, reader.clock, context, names)
                        .await?;
                if constants && !matches!(head, Head::Join(_) | Head::Cast(_)) {
                    continue;
                }
                let branches = eliminations.iter().any(|elimination| {
                    matches!(elimination, Elimination::Match(_) | Elimination::Take(_))
                });
                return Err(match branches {
                    true => Wrong::UndecidedPath,
                    false => Wrong::Stuck,
                });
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
#[waits]
fn value_form_call<'w, 'b>(
    reader: Reader<'w, 'b>,
    (global, instance): (Global, Instance),
    rest: &'w [Elimination],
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
                    reader.declaration_whole(global).await?,
                    Some((Declaration::External { .. }, _))
                )
                && {
                    let Some((declaration, source)) = reader.declaration(global).await? else {
                        return Ok(false);
                    };
                    let type_ = reader
                        .evaluate(source, instance, Environment::EMPTY, declaration.type_())
                        .await?;
                    matches!(
                        world.store.node(reader.weak_head(type_).await?),
                        Node::FunctionType { .. }
                    ) && chosen_type(reader, type_).await?
                }
        }
    })
}

/// Whether a field written with `mark` is dropped from a value form.
fn erased_mark(mark: Option<Class>) -> bool {
    matches!(mark, Some(Class::Ghost | Class::Proposition))
}
