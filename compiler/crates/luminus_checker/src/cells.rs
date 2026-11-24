//! A record in a cell and an array as values (`language/memory.md`, A
//! record in a cell, The cells of the fields, Arrays).
//!
//! **The frame.** The type of a cell whose fields have cells is a record:
//! a tuple type or a `type` of one constructor, at the parameters it is
//! applied to; or a some-type of one, a tuple type whose binders are all
//! held at `ghost` but the last, the value, whose type is a record. The
//! parameters a some-type leaves out come first in its frame, then the
//! fields of its value, each given a new variable. A cell of
//! `Unaligned(R)` has the frame of `R` with each field that has a cell at
//! `Unaligned` of its type, where it has no parameter left out and no
//! field mentions another.
//!
//! **A field mentions** a binder of the frame before it that its type
//! names with definitions folded, directly or through one it mentions.
//! The cell of a field held in the program is its type where it
//! mentions nothing, and otherwise the some-type of what it mentions, in
//! order, each held at `ghost`, then the field.
//!
//! **An array** where code runs is the list of `.Initialized` of each
//! item, a value of the `List(Content(T))` its term states; an item
//! repeated is taken as many times as the closed count of its type says.
//!
//! Time: O(the binders of the frame up to the field, each walked for the
//! binders before it its type names), per address; O(the items) for an
//! array, each a step.

use luminus_structures::natural;
use luminus_terms::{Class, Declaration, Form, Known, MemoryFormer, Stating, Table};

use crate::evaluate::Reader;
use crate::values::{Closure, Elimination, Global, Head, Instance, Node, Value};
use crate::world::Wrong;
use luminus_rules::{Chain, FrozenArray, InRun, waits};

/// A binder of a frame: its type under the binders before it, its mark,
/// and the value that stands for it: a new variable, or the field of
/// the value the frame is read at.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FrameBinder {
    pub(crate) type_: Value,
    pub(crate) mark: Option<Class>,
    pub(crate) variable: Value,
}

/// The frame of a cell type: the parameters a some-type leaves out, then
/// the fields of its record, read by `reader`, which has a variable for
/// each binder that is not given a field.
pub(crate) struct Frame<'w, 'b> {
    pub(crate) reader: Reader<'w, 'b>,
    pub(crate) parameters: usize,
    pub(crate) binders: Vec<FrameBinder>,
}

/// A declared former the block states it knows, applied: the former, its
/// instance, what it is stated, and its arguments.
pub(crate) type KnownFormer = (Global, Instance, Known, Vec<Value>);

impl<'w, 'b> Reader<'w, 'b> {
    /// A declared former of the backend's table or of memory applied, at
    /// its weak head: what it is stated, and its arguments.
    #[waits]
    pub(crate) fn table_former(self, type_: Value) -> Result<Option<KnownFormer>, Wrong> {
        let type_ = self.weak_head(type_).await?;
        let Some((global, instance, arguments)) = self.applied(type_) else {
            return Ok(None);
        };
        Ok(match self.known(global) {
            Some(known @ Known::Former { .. }) => Some((global, instance, known, arguments)),
            _ => None,
        })
    }

    /// `T` of a `Pointer(T)`; none for any other type.
    #[waits]
    pub(crate) fn pointed(self, type_: Value) -> Result<Option<Value>, Wrong> {
        Ok(match self.table_former(type_).await? {
            Some((
                _,
                _,
                Known::Former {
                    memory: Some(MemoryFormer::Pointer),
                    ..
                },
                arguments,
            )) => match arguments[..] {
                [of] => Some(of),
                _ => None,
            },
            _ => None,
        })
    }

    /// The former `Array`, its instance, and `T` and `n` of an
    /// `Array(T, n)`; none for any other type.
    #[waits]
    pub(crate) fn array_parts(
        self,
        type_: Value,
    ) -> Result<Option<(Global, Instance, [Value; 2])>, Wrong> {
        Ok(match self.table_former(type_).await? {
            Some((
                global,
                instance,
                Known::Former {
                    table: Some(Table::Array),
                    ..
                },
                arguments,
            )) => match arguments[..] {
                [held, count] => Some((global, instance, [held, count])),
                _ => None,
            },
            _ => None,
        })
    }

    /// `List(Content(T))`, the cells of an `Array(T, n)` of the former
    /// `array`, read through the members the former states its cells are
    /// (`language/memory.md`, Arrays); none where it states none.
    #[waits]
    pub(crate) fn cells_type(
        self,
        array: Global,
        instance: Instance,
        held: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some(Known::Former {
            cells: Some([list, content]),
            ..
        }) = self.known(array)
        else {
            return Ok(None);
        };
        let (content, content_instance) = self.global(array.source, instance, content, None);
        let content = self.mention(content, content_instance).await?;
        let content = self.apply(content, self.freeze(&[held])).await?;
        let (list, list_instance) = self.global(array.source, instance, list, None);
        let list = self.mention(list, list_instance).await?;
        self.apply(list, self.freeze(&[content])).await.map(Some)
    }

    /// The value of an array where code runs (`Form::Array`): the list of
    /// `.Initialized` of each item, of the type its term states of its
    /// cells.
    #[waits]
    pub(crate) fn array_value(self, closure: Closure) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let Form::Array {
            type_,
            cells,
            items,
            repeated,
        } = block.form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let (source, instance, environment) =
            (closure.source, closure.instance, closure.environment);
        let cells = self.evaluate(source, instance, environment, cells).await?;
        let cells = self.weak_head(cells).await?;
        let Some((list, list_instance, list_arguments)) = self
            .rigid_parts(cells)
            .map(|(list, instance, arguments)| (list, instance, self.freeze(&arguments)))
        else {
            return Err(Wrong::Malformed);
        };
        let content = match *list_arguments {
            [content] => self.weak_head(content).await?,
            _ => return Err(Wrong::Malformed),
        };
        let Some((content_former, content_instance, held)) = self
            .rigid_parts(content)
            .map(|(former, instance, held)| (former, instance, self.freeze(&held)))
        else {
            return Err(Wrong::Malformed);
        };
        let list_block = self.world.source(list.source);
        let content_block = self.world.source(content_former.source);
        let (Some(Known::List), [empty, prepend], Some(Known::Content), [_, initialized]) = (
            self.known(list),
            list_block.constructors(list.member),
            self.known(content_former),
            content_block.constructors(content_former.member),
        ) else {
            return Err(Wrong::Malformed);
        };
        let at = |global: Global, member| Global {
            source: global.source,
            member,
        };
        let (empty, prepend, initialized) = (
            at(list, *empty),
            at(list, *prepend),
            at(content_former, *initialized),
        );
        let mut values: &[Value] = &[];
        let initialized_natural = self.natural_of_constructor(initialized).await?;
        for index in 0..items.len() {
            let item = self
                .evaluate(source, instance, environment, items.get(index))
                .await?;
            let each = {
                let mut arguments = held.to_vec();
                arguments.push(item);
                self.built(
                    initialized,
                    content_instance,
                    &arguments,
                    initialized_natural,
                )
            };
            values = self.with(values, each);
        }
        let count = if repeated {
            let array = self.evaluate(source, instance, environment, type_).await?;
            let Some((_, _, [_, count])) = self.array_parts(array).await? else {
                return Err(Wrong::Malformed);
            };
            let count = self.weak_head(count).await?;
            let Node::Natural { magnitude, .. } = self.store().node(count) else {
                return Ok(self.store().value(Node::Waits {
                    head: Head::Repeated(closure),
                    spine: crate::values::Spine::NONE,
                }));
            };
            natural::to_word(self.store().words(magnitude)).ok_or(Wrong::Bound)?
        } else {
            values.len() as u64
        };
        let mut value = self
            .constructed(empty, list_instance, list_arguments)
            .await?;
        let prepend_natural = self.natural_of_constructor(prepend).await?;
        for index in (0..count).rev() {
            let item = if repeated {
                *values.first().ok_or(Wrong::Malformed)?
            } else {
                values[index as usize]
            };
            let mut arguments = list_arguments.to_vec();
            arguments.extend([item, value]);
            value = self.built(prepend, list_instance, &arguments, prepend_natural);
        }
        Ok(value)
    }

    /// The type of an array of one item repeated, as its term states.
    #[waits]
    pub(crate) fn repeated_type(self, closure: Closure) -> Result<Value, Wrong> {
        let Form::Array { type_, .. } = self.world.source(closure.source).form(closure.term) else {
            return Err(Wrong::Malformed);
        };
        self.evaluate(closure.source, closure.instance, closure.environment, type_)
            .await
    }

    /// The type a cut or a mend states of what it gives.
    #[waits]
    pub(crate) fn moved_type(self, closure: Closure) -> Result<Value, Wrong> {
        let (Form::Cut { pieces: type_, .. } | Form::Mend { type_, .. }) =
            self.world.source(closure.source).form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        self.evaluate(closure.source, closure.instance, closure.environment, type_)
            .await
    }

    /// The frame of a cell type, each binder a new variable; none where
    /// the type is no record, no some-type of one and no packed one.
    #[waits]
    pub(crate) fn frame(self, cell: Value) -> Result<Option<Frame<'w, 'b>>, Wrong> {
        self.frame_at(cell, None).await
    }

    /// The frame of a cell type, each binder the field of `value` where
    /// one is given, and a new variable otherwise: a packed cell is read
    /// through `unpack`, and each field with a cell through `pack`.
    #[waits]
    pub(crate) fn frame_at(
        self,
        cell: Value,
        value: Option<Value>,
    ) -> Result<Option<Frame<'w, 'b>>, Wrong> {
        Ok(self
            .frame_into(cell, value)
            .await?
            .map(|(reader, parameters, binders)| Frame {
                reader,
                parameters,
                binders,
            }))
    }

    /// The frame of a cell type, as `frame_at` reads it: its reader, its
    /// parameters and its binders.
    #[waits]
    fn frame_into(
        self,
        cell: Value,
        value: Option<Value>,
    ) -> Result<Option<(Reader<'w, 'b>, usize, Vec<FrameBinder>)>, Wrong> {
        let cell = self.weak_head(cell).await?;
        let unaligned = self
            .table_former(cell)
            .await?
            .and_then(|former| match former {
                (
                    unaligned,
                    instance,
                    Known::Former {
                        table: Some(Table::Unaligned),
                        ..
                    },
                    arguments,
                ) => Some((unaligned, instance, <[Value; 1]>::try_from(arguments).ok())),
                _ => None,
            });
        if let Some((unaligned, instance, arguments)) = unaligned {
            let Some([inner]) = arguments else {
                return Ok(None);
            };
            let Some((fresh_reader, fresh_parameters, fresh)) = self
                .frame_into(inner, None)
                .await?
                .map(|(reader, parameters, binders)| (reader, parameters, self.freeze(&binders)))
            else {
                return Ok(None);
            };
            if fresh_parameters != 0 {
                return Ok(None);
            }
            for position in 0..fresh.len() {
                if !mentioned_before(fresh_reader, fresh, position)
                    .await?
                    .is_empty()
                {
                    return Ok(None);
                }
            }
            // At a value, the record read through `unpack`, and each field
            // with a cell given through `pack`.
            let packing = move |packs| {
                self.world
                    .rules
                    .as_ref()
                    .ok()
                    .and_then(|rules| rules.stated(Stating::Packing { packs }, Some(unaligned)))
            };
            let (reader, parameters, read) = match value {
                None => (fresh_reader, fresh_parameters, fresh),
                Some(value) => {
                    let Some((unpack, at)) = packing(false) else {
                        return Ok(None);
                    };
                    let unpack = self.mention(unpack, at).await?;
                    let unpacked = self.apply(unpack, self.freeze(&[inner, value])).await?;
                    match self.frame_into(inner, Some(unpacked)).await?.map(
                        |(reader, parameters, binders)| (reader, parameters, self.freeze(&binders)),
                    ) {
                        Some(read) => read,
                        None => return Ok(None),
                    }
                }
            };
            let mut binders: &[FrameBinder] = &[];
            for &(mut binder) in read {
                if reader.has_cell(binder).await? == Some(true) {
                    if value.is_some() {
                        let Some((pack, at)) = packing(true) else {
                            return Ok(None);
                        };
                        let pack = self.mention(pack, at).await?;
                        binder.variable = self
                            .apply(pack, self.freeze(&[binder.type_, binder.variable]))
                            .await?;
                    }
                    let former = self.mention(unaligned, instance).await?;
                    binder.type_ = self.apply(former, self.freeze(&[binder.type_])).await?;
                }
                binders = self.with(binders, binder);
            }
            return Ok(Some((reader, parameters, binders.to_vec())));
        }
        let mut reader = self;
        let mut parameters = 0;
        let mut kept: Chain<FrameBinder> = Chain::EMPTY;
        let mut record = cell;
        let mut record_value = value;
        // A some-type cell a record: its parameters, then the record.
        if let Node::TupleType(closure) = self.store().node(cell) {
            let count = self.binders(closure);
            let marks = self.freeze(&self.world.binder_marks(closure));
            if count >= 2
                && marks[..count - 1]
                    .iter()
                    .all(|mark| *mark == Some(Class::Ghost))
            {
                let mut values = FrozenArray::new();
                for index in 0..count - 1 {
                    let given = match value {
                        Some(value) => Some(self.project(value, index as u32).await?),
                        None => None,
                    };
                    let binder;
                    (reader, binder) = reader
                        .push_binder(closure, values.read(), marks[index], given)
                        .await?;
                    values = values.push(self, binder.variable);
                    kept = kept.with(self, binder);
                }
                let inner = reader.binder_type(closure, values.read()).await?;
                let inner = reader.weak_head(inner).await?;
                let inner_value = match value {
                    Some(value) => Some(self.project(value, (count - 1) as u32).await?),
                    None => None,
                };
                if reader
                    .record_closure_at(inner, inner_value)
                    .await?
                    .is_some()
                {
                    record = inner;
                    record_value = inner_value;
                    parameters = values.len();
                } else {
                    reader = self;
                    parameters = 0;
                    kept = Chain::EMPTY;
                }
            }
        }
        let Some((closure, mut values)) = reader
            .record_closure_at(record, record_value)
            .await?
            .map(|(closure, values)| (closure, FrozenArray::of(self, &values)))
        else {
            return Ok(None);
        };
        let marks = self.freeze(&self.world.binder_marks(closure));
        let first = values.len();
        for index in first..marks.len() {
            let given = match record_value {
                Some(record) => Some(self.project(record, (index - first) as u32).await?),
                None => None,
            };
            let binder;
            (reader, binder) = reader
                .push_binder(closure, values.read(), marks[index], given)
                .await?;
            values = values.push(self, binder.variable);
            kept = kept.with(self, binder);
        }
        let mut binders: Vec<FrameBinder> = kept.last_first().collect();
        binders.reverse();
        Ok(Some((reader, parameters, binders)))
    }

    /// The next binder of `closure`, given the value `given`, or a new
    /// variable where none is, with `values` the binders before it, and
    /// this reader, under the new variable where one is made.
    #[waits]
    fn push_binder(
        self,
        closure: Closure,
        values: &'w [Value],
        mark: Option<Class>,
        given: Option<Value>,
    ) -> Result<(Reader<'w, 'b>, FrameBinder), Wrong> {
        let type_ = self.binder_type(closure, values).await?;
        let (reader, variable) = match given {
            Some(given) => (self, given),
            None => self.bound(type_),
        };
        Ok((
            reader,
            FrameBinder {
                type_,
                mark,
                variable,
            },
        ))
    }

    /// The binders of the fields of a record type at its weak head, and
    /// the values they are read under before the first field: a tuple
    /// type's, or the constructor's of a `type` of one constructor at the
    /// parameters it is applied to.
    #[waits]
    pub(crate) fn record_closure(
        self,
        record: Value,
    ) -> Result<Option<(Closure, Vec<Value>)>, Wrong> {
        self.record_closure_at(record, None).await
    }

    /// The binders of the fields of a record type, as `record_closure`
    /// reads them; of a variant, a `type` of several constructors, those
    /// of the constructor `value` is of, where a value is given
    /// (`language/memory.md`, A variant in a cell).
    #[waits]
    pub(crate) fn record_closure_at(
        self,
        record: Value,
        value: Option<Value>,
    ) -> Result<Option<(Closure, Vec<Value>)>, Wrong> {
        let store = self.store();
        Ok(match store.node(record) {
            Node::TupleType(closure) => Some((closure, Vec::new())),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let Some((Declaration::Former { parameters, .. }, _)) =
                    self.declaration(global).await?
                else {
                    return Ok(None);
                };
                let block = self.world.source(global.source);
                let constructor = match (block.constructors(global.member), value) {
                    ([constructor], _) => Global {
                        source: global.source,
                        member: *constructor,
                    },
                    (_, Some(value)) => {
                        let value = self.weak_head(value).await?;
                        let Some((constructor, ..)) = self.rigid_parts(value) else {
                            return Ok(None);
                        };
                        match self.declaration(constructor).await? {
                            Some((Declaration::Constructor { former, .. }, _))
                                if constructor.source == global.source
                                    && former == global.member => {}
                            _ => return Ok(None),
                        }
                        constructor
                    }
                    _ => return Ok(None),
                };
                let declared = self.declared_type(constructor, instance).await?;
                let Node::FunctionType { closure, .. } = store.node(declared) else {
                    return Ok(None);
                };
                let arguments = store.list(arguments);
                let Some(parameters) = arguments.get(..parameters as usize) else {
                    return Ok(None);
                };
                Some((closure, parameters.to_vec()))
            }
            _ => None,
        })
    }

    /// Whether a binder of a frame has a cell: it is held in the program
    /// and its type is. None where the class of its type is not known.
    #[waits]
    pub(crate) fn has_cell(self, binder: FrameBinder) -> Result<Option<bool>, Wrong> {
        if matches!(binder.mark, Some(Class::Ghost | Class::Tracked)) {
            return Ok(Some(false));
        }
        let held = self.held_as(binder.type_).await?;
        Ok(held.map(|held| held == crate::layout::Held::Program))
    }

    /// Whether `value`, with definitions folded, names the variable at
    /// `level`: nothing is opened. A hole names what its scope names.
    #[waits]
    pub fn names_variable(self, value: Value, level: u32) -> Result<bool, Wrong> {
        self.names_variable_at(value, level, false).await
    }

    /// Whether `value`, with definitions folded and each hole read
    /// through once told, names the variable at `level`: a decision that
    /// waits on the holes it reads (`luminus_elaboration`, `closure.rs`).
    #[waits]
    pub fn names_variable_told(self, value: Value, level: u32) -> Result<bool, Wrong> {
        self.names_variable_at(value, level, true).await
    }

    #[waits]
    fn names_variable_at(self, value: Value, level: u32, told: bool) -> Result<bool, Wrong> {
        let value = match told {
            true => self.holes_read(value).await?,
            false => value,
        };
        let store = self.store();
        let parts = {
            let mut parts: Vec<Value> = Vec::new();
            let mut closures: Vec<Closure> = Vec::new();
            match store.node(value) {
                Node::Sort { .. } | Node::Natural { .. } | Node::Family(_) => {}
                Node::FunctionType { closure, .. }
                | Node::Function { closure, .. }
                | Node::TupleType(closure) => closures.push(closure),
                Node::Tuple(values) => parts.extend_from_slice(store.list(values)),
                Node::Rigid { arguments, .. } => parts.extend_from_slice(store.list(arguments)),
                Node::Proof { proposition } => parts.push(proposition),
                Node::Ap {
                    family,
                    left,
                    right,
                } => parts.extend([family, left, right]),
                Node::Offset { rest, .. } => parts.push(rest),
                Node::Word { type_, .. } => parts.push(type_),
                Node::Allocated { call, .. } => parts.push(call),
                Node::Waits { head, spine } => {
                    match head {
                        Head::Variable(other) if other == level => return Ok(true),
                        Head::Variable(_) | Head::Global(..) => {}
                        Head::Cast(cast) => parts.extend([cast.from, cast.to, cast.value]),
                        Head::Join(statement) => {
                            closures.push(store.statement_closure(statement).closure);
                        }
                        Head::Repeated(closure)
                        | Head::Moved(closure)
                        | Head::KindHole { closure, .. } => closures.push(closure),
                        Head::Hole { scope, .. } => {
                            parts.extend(store.environment_values(scope));
                        }
                    }
                    for elimination in store.eliminations(spine) {
                        match elimination {
                            Elimination::Apply(arguments) => {
                                parts.extend_from_slice(store.list(arguments));
                            }
                            Elimination::Project(_) => {}
                            Elimination::Field { type_, .. } => parts.push(type_),
                            Elimination::Match(closure) => closures.push(closure),
                            Elimination::Take(statement) => {
                                closures.push(store.statement_closure(statement).closure);
                            }
                        }
                    }
                }
            }
            for closure in closures {
                let range = self.world.source(closure.source).free_range(closure.term);
                for index in 0..range {
                    if let Some(value) = store.lookup(closure.environment, index) {
                        parts.push(value);
                    }
                }
            }
            self.freeze(&parts)
        };
        for &part in parts {
            if self.names_variable_at(part, level, told).await? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

impl<'w, 'b> Frame<'w, 'b> {
    /// What the binder at `position` mentions among those before it,
    /// directly or through one it mentions, in the order of the frame.
    #[waits]
    pub(crate) fn mentioned_before<'f>(&'f self, position: usize) -> Result<Vec<usize>, Wrong> {
        let binders = self.reader.freeze(&self.binders);
        mentioned_before(self.reader, binders, position).await
    }
}

/// What the binder at `position` of a frame of `binders`, read by
/// `reader`, mentions among those before it, directly or through one it
/// mentions, in the order of the frame.
#[waits]
pub(crate) fn mentioned_before<'w, 'b>(
    reader: Reader<'w, 'b>,
    binders: &'w [FrameBinder],
    position: usize,
) -> Result<Vec<usize>, Wrong> {
    // For each binder read, those it mentions, sorted.
    let mut whole: &[&'w [usize]] = &[];
    for at in 0..position + 1 {
        let mut direct: &[usize] = &[];
        for before in 0..at {
            let Node::Waits {
                head: Head::Variable(level),
                ..
            } = reader.store().node(binders[before].variable)
            else {
                return Err(Wrong::Malformed);
            };
            if reader.names_variable(binders[at].type_, level).await? {
                direct = reader.with(direct, before);
            }
        }
        let mut closed = Vec::new();
        for &before in direct {
            closed.extend(whole[before].iter().copied());
            closed.push(before);
        }
        closed.sort_unstable();
        closed.dedup();
        whole = reader.with(whole, reader.freeze(&closed));
    }
    Ok(whole.last().map_or_else(Vec::new, |last| last.to_vec()))
}
