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
//! result; for a variable, its value's names, each once, and the
//! refinements that take it apart; for a value form, one step for each
//! node read. Space: a stack of the parts of a value still to read.

use luminus_terms::{Class, Declaration, Form, Known, Read};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{Elimination, Environment, Global, Head, Instance, Node, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::{Bound, Context, Wrong};

/// Whether a binder of `type_`, read by `reader`, is chosen at compile
/// time where its function runs: its type is a sort, or a function type
/// whose result is one.
pub(crate) fn chosen_type(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<bool, Wrong> {
    let store = reader.store();
    let head = reader.weak_head(type_).driven(work)?;
    match store.node(head) {
        Node::Sort { .. } => Ok(true),
        Node::FunctionType { closure, .. } => {
            let variables: Vec<Value> = (0..reader.binders(closure) as u32)
                .map(|index| store.variable(reader.depth + index))
                .collect();
            let result = reader.result_slice(closure, &variables).driven(work)?;
            let result = reader.weak_head(result).driven(work)?;
            Ok(matches!(store.node(result), Node::Sort { .. }))
        }
        _ => Ok(false),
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
                for name in self.named(value).driven(work)? {
                    if !self.closed_variable(work, context, name)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            for whole in self.taken_from(self.refinements(context), level) {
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

/// Whether the checker computes `value`, the subject of a branch read by
/// `reader`, in each copy: it comes to a constructor, or stops only at
/// constants of the definition.
pub(crate) fn decided(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    value: Value,
) -> Result<bool, Wrong> {
    let world = reader.world;
    let whole = Reader {
        clock: world.whole_clock(),
        ..reader
    };
    let value = whole.weak_head(value).driven(work)?;
    if !matches!(world.store.node(value), Node::Waits { .. }) {
        return Ok(true);
    }
    let names = world.named(value).driven(work)?;
    Ok(!names.is_empty() && world.all_closed(work, reader.context, names)?)
}

/// Reads `value`, of `type_` where it is known, to a normal form part by
/// part: a value form, or stopped only at constants of the definition.
/// A loop over a stack of the parts still to read.
pub(crate) fn value_form(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    value: Value,
    type_: Option<Value>,
) -> Result<(), Wrong> {
    let world = reader.world;
    let store = &world.store;
    let context = reader.context;
    // Every definition of the block unfolds: a copy is computed where the
    // block is whole.
    let reader = Reader {
        clock: world.whole_clock(),
        ..reader
    };
    let mut stack = vec![(value, type_)];
    while let Some((value, type_)) = stack.pop() {
        work.step()?;
        let value = reader.weak_head(value).driven(work)?;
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
            Node::Offset { rest, .. } => stack.push((rest, None)),
            Node::Tuple(fields) => {
                let read = type_
                    .map(|type_| reader.read_type(type_).driven(work))
                    .transpose()?;
                let marks = match read {
                    Some(read) => match store.node(read) {
                        Node::TupleType(closure) => world.binder_marks(closure),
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
                    && value_form_call(reader, work, (global, instance), rest)?
                {
                    stack.extend(store.list(*arguments).iter().map(|&part| (part, None)));
                    continue;
                }
                // A proof nothing reads.
                if let Head::Variable(level) = head
                    && let Some(node) = world.variable_node(context, level)
                    && reader.is_proposition(node.type_).driven(work)?
                {
                    continue;
                }
                // What each copy computes: it names constants of the
                // definition, and nothing else that varies.
                let names = world.named(value).driven(work)?;
                let constants = !names.is_empty() && world.all_closed(work, context, names)?;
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
                    let type_ = reader
                        .evaluate(
                            global.source,
                            instance,
                            Environment::EMPTY,
                            declaration.type_(),
                        )
                        .driven(work)?;
                    matches!(
                        world.store.node(reader.weak_head(type_).driven(work)?),
                        Node::FunctionType { .. }
                    ) && chosen_type(reader, work, type_)?
                }
        }
    })
}

/// Whether a field written with `mark` is dropped from a value form.
fn erased_mark(mark: Option<Class>) -> bool {
    matches!(mark, Some(Class::Ghost | Class::Proposition))
}
