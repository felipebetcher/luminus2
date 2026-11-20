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
use luminus_terms::{Class, Declaration, Form, Known, MemoryFormer, Read as _, Stating, Table};

use crate::evaluate::{Reader, Work};
use crate::values::{Closure, Elimination, Global, Head, Instance, Node, Resume, Value};
use crate::world::Wrong;

/// A binder of a frame: its type under the binders before it, its mark,
/// and the value that stands for it: a new variable, or the field of
/// the value the frame is read at.
#[derive(Clone, Copy)]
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
    pub(crate) fn table_former(
        self,
        work: &mut Work<'_>,
        type_: Value,
    ) -> Result<Option<KnownFormer>, Wrong> {
        let type_ = self.weak_head(work, type_)?;
        let Some((global, instance, arguments)) = self.applied(type_) else {
            return Ok(None);
        };
        Ok(match self.known(global) {
            Some(known @ Known::Former { .. }) => Some((global, instance, known, arguments)),
            _ => None,
        })
    }

    /// `T` of a `Pointer(T)`; none for any other type.
    pub(crate) fn pointed(self, work: &mut Work<'_>, type_: Value) -> Result<Option<Value>, Wrong> {
        Ok(match self.table_former(work, type_)? {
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
    pub(crate) fn array_parts(
        self,
        work: &mut Work<'_>,
        type_: Value,
    ) -> Result<Option<(Global, Instance, [Value; 2])>, Wrong> {
        Ok(match self.table_former(work, type_)? {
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
    pub(crate) fn cells_type(
        self,
        work: &mut Work<'_>,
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
        let mention = |target| {
            let (global, instance) = self.global(array.source, instance, target, None);
            self.mention(global, instance)
        };
        let content = self.apply(work, mention(content)?, &[held])?;
        self.apply(work, mention(list)?, &[content]).map(Some)
    }

    /// The value of an array where code runs (`Form::Array`): the list of
    /// `.Initialized` of each item, of the type its term states of its
    /// cells.
    pub(crate) fn array_value(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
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
        let evaluate = |work: &mut Work<'_>, term| {
            self.evaluate(
                work,
                closure.source,
                closure.instance,
                closure.environment,
                term,
            )
        };
        let cells = evaluate(work, cells)?;
        let cells = self.weak_head(work, cells)?;
        let Some((list, list_instance, list_arguments)) = self.rigid_parts(cells) else {
            return Err(Wrong::Malformed);
        };
        let content = match list_arguments[..] {
            [content] => self.weak_head(work, content)?,
            _ => return Err(Wrong::Malformed),
        };
        let Some((content_former, content_instance, held)) = self.rigid_parts(content) else {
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
        let mut values = Vec::with_capacity(items.len());
        for item in items.iter() {
            let item = evaluate(work, item)?;
            let mut arguments = held.clone();
            arguments.push(item);
            values.push(self.constructed(
                at(content_former, *initialized),
                content_instance,
                &arguments,
            ));
        }
        let count = if repeated {
            let array = evaluate(work, type_)?;
            let Some((_, _, [_, count])) = self.array_parts(work, array)? else {
                return Err(Wrong::Malformed);
            };
            let count = self.weak_head(work, count)?;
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
        let mut value = self.constructed(at(list, *empty), list_instance, &list_arguments);
        for index in (0..count).rev() {
            work.step()?;
            let item = if repeated {
                *values.first().ok_or(Wrong::Malformed)?
            } else {
                values[index as usize]
            };
            let mut arguments = list_arguments.clone();
            arguments.extend([item, value]);
            value = self.constructed(at(list, *prepend), list_instance, &arguments);
        }
        Ok(value)
    }

    /// The type of an array of one item repeated, as its term states.
    pub(crate) fn repeated_type(
        self,
        work: &mut Work<'_>,
        closure: Closure,
    ) -> Result<Value, Wrong> {
        let Form::Array { type_, .. } = self.world.source(closure.source).form(closure.term) else {
            return Err(Wrong::Malformed);
        };
        self.evaluate(
            work,
            closure.source,
            closure.instance,
            closure.environment,
            type_,
        )
    }

    /// The type a cut or a mend states of what it gives.
    pub(crate) fn moved_type(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        let (Form::Cut { pieces: type_, .. } | Form::Mend { type_, .. }) =
            self.world.source(closure.source).form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        self.evaluate(
            work,
            closure.source,
            closure.instance,
            closure.environment,
            type_,
        )
    }

    /// The frame of a cell type, each binder a new variable; none where
    /// the type is no record, no some-type of one and no packed one.
    pub(crate) fn frame(
        self,
        work: &mut Work<'_>,
        cell: Value,
    ) -> Result<Option<Frame<'w, 'b>>, Wrong> {
        self.frame_at(work, cell, None)
    }

    /// The frame of a cell type, each binder the field of `value` where
    /// one is given, and a new variable otherwise: a packed cell is read
    /// through `unpack`, and each field with a cell through `pack`.
    pub(crate) fn frame_at(
        self,
        work: &mut Work<'_>,
        cell: Value,
        value: Option<Value>,
    ) -> Result<Option<Frame<'w, 'b>>, Wrong> {
        let cell = self.weak_head(work, cell)?;
        if let Some((
            unaligned,
            instance,
            Known::Former {
                table: Some(Table::Unaligned),
                ..
            },
            arguments,
        )) = self.table_former(work, cell)?
        {
            let [inner] = arguments[..] else {
                return Ok(None);
            };
            let Some(fresh) = work.nested(|work| self.frame(work, inner))? else {
                return Ok(None);
            };
            if fresh.parameters != 0 {
                return Ok(None);
            }
            for position in 0..fresh.binders.len() {
                if !fresh.mentioned_before(work, position)?.is_empty() {
                    return Ok(None);
                }
            }
            // At a value, the record read through `unpack`, and each field
            // with a cell given through `pack`.
            let packing = |packs| {
                self.world
                    .rules
                    .as_ref()
                    .ok()
                    .and_then(|rules| rules.stated(Stating::Packing { packs }, Some(unaligned)))
            };
            let mut frame = match value {
                None => fresh,
                Some(value) => {
                    let Some((unpack, at)) = packing(false) else {
                        return Ok(None);
                    };
                    let unpacked = self.apply(work, self.mention(unpack, at)?, &[inner, value])?;
                    match work.nested(|work| self.frame_at(work, inner, Some(unpacked)))? {
                        Some(frame) => frame,
                        None => return Ok(None),
                    }
                }
            };
            let reader = frame.reader;
            for binder in &mut frame.binders {
                if reader.has_cell(work, *binder)? == Some(true) {
                    if value.is_some() {
                        let Some((pack, at)) = packing(true) else {
                            return Ok(None);
                        };
                        let pack = self.mention(pack, at)?;
                        binder.variable =
                            self.apply(work, pack, &[binder.type_, binder.variable])?;
                    }
                    let former = self.mention(unaligned, instance)?;
                    binder.type_ = self.apply(work, former, &[binder.type_])?;
                }
            }
            return Ok(Some(frame));
        }
        let mut frame = Frame {
            reader: self,
            parameters: 0,
            binders: Vec::new(),
        };
        let mut record = cell;
        let mut record_value = value;
        // A some-type cell a record: its parameters, then the record.
        if let Node::TupleType(closure) = self.store().node(cell) {
            let count = self.binders(closure);
            let marks = binder_marks(self, closure);
            if count >= 2
                && marks[..count - 1]
                    .iter()
                    .all(|mark| *mark == Some(Class::Ghost))
            {
                let mut values = Vec::new();
                for (index, mark) in marks[..count - 1].iter().enumerate() {
                    let given = match value {
                        Some(value) => Some(self.project(work, value, index as u32)?),
                        None => None,
                    };
                    frame.push(work, closure, &mut values, *mark, given)?;
                }
                let inner = frame.reader.binder_type(work, closure, &values)?;
                let inner = frame.reader.weak_head(work, inner)?;
                let inner_value = match value {
                    Some(value) => Some(self.project(work, value, (count - 1) as u32)?),
                    None => None,
                };
                if frame
                    .reader
                    .record_closure_at(work, inner, inner_value)?
                    .is_some()
                {
                    record = inner;
                    record_value = inner_value;
                    frame.parameters = values.len();
                } else {
                    frame = Frame {
                        reader: self,
                        parameters: 0,
                        binders: Vec::new(),
                    };
                }
            }
        }
        let Some((closure, mut values)) =
            frame.reader.record_closure_at(work, record, record_value)?
        else {
            return Ok(None);
        };
        let marks = binder_marks(self, closure);
        let first = values.len();
        for (index, mark) in marks.iter().enumerate().skip(first) {
            let given = match record_value {
                Some(record) => Some(self.project(work, record, (index - first) as u32)?),
                None => None,
            };
            frame.push(work, closure, &mut values, *mark, given)?;
        }
        Ok(Some(frame))
    }

    /// The binders of the fields of a record type at its weak head, and
    /// the values they are read under before the first field: a tuple
    /// type's, or the constructor's of a `type` of one constructor at the
    /// parameters it is applied to.
    pub(crate) fn record_closure(
        self,
        work: &mut Work<'_>,
        record: Value,
    ) -> Result<Option<(Closure, Vec<Value>)>, Wrong> {
        self.record_closure_at(work, record, None)
    }

    /// The binders of the fields of a record type, as `record_closure`
    /// reads them; of a variant, a `type` of several constructors, those
    /// of the constructor `value` is of, where a value is given
    /// (`language/memory.md`, A variant in a cell).
    pub(crate) fn record_closure_at(
        self,
        work: &mut Work<'_>,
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
                let Some(Declaration::Former { parameters, .. }) = self.declaration(global) else {
                    return Ok(None);
                };
                let block = self.world.source(global.source);
                let constructor = match (block.constructors(global.member), value) {
                    ([constructor], _) => Global {
                        source: global.source,
                        member: *constructor,
                    },
                    (_, Some(value)) => {
                        let value = self.weak_head(work, value)?;
                        let Some((constructor, ..)) = self.rigid_parts(value) else {
                            return Ok(None);
                        };
                        match self.declaration(constructor) {
                            Some(Declaration::Constructor { former, .. })
                                if constructor.source == global.source
                                    && former == global.member => {}
                            _ => return Ok(None),
                        }
                        constructor
                    }
                    _ => return Ok(None),
                };
                let declared = self.declared_type(work, constructor, instance)?;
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
    pub(crate) fn has_cell(
        self,
        work: &mut Work<'_>,
        binder: FrameBinder,
    ) -> Result<Option<bool>, Wrong> {
        if matches!(binder.mark, Some(Class::Ghost | Class::Tracked)) {
            return Ok(Some(false));
        }
        Ok(self
            .held_as(work, binder.type_)?
            .map(|held| held == crate::layout::Held::Program))
    }

    /// Whether `value`, with definitions folded, names the variable at
    /// `level`: nothing is opened.
    pub(crate) fn names_variable(
        self,
        work: &mut Work<'_>,
        value: Value,
        level: u32,
    ) -> Result<bool, Wrong> {
        work.nested(|work| self.names_variable_at(work, value, level))
    }

    fn names_variable_at(
        self,
        work: &mut Work<'_>,
        value: Value,
        level: u32,
    ) -> Result<bool, Wrong> {
        work.step()?;
        let store = self.store();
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
                    Head::Repeated(closure) | Head::Moved(closure) => closures.push(closure),
                    Head::Unanswered(id) => match store.waiting_of(id).resume {
                        Resume::Value(stands) => parts.push(stands),
                        Resume::Closure(closure) => closures.push(closure),
                    },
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
        for part in parts {
            if self.names_variable(work, part, level)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

impl Frame<'_, '_> {
    /// Gives the next binder of `closure` the value `given`, or a new
    /// variable where none is, with `values` the binders before it.
    fn push(
        &mut self,
        work: &mut Work<'_>,
        closure: Closure,
        values: &mut Vec<Value>,
        mark: Option<Class>,
        given: Option<Value>,
    ) -> Result<(), Wrong> {
        let type_ = self.reader.binder_type(work, closure, values)?;
        let variable = match given {
            Some(given) => given,
            None => {
                let (inside, variable) = self.reader.bound(type_);
                self.reader = inside;
                variable
            }
        };
        values.push(variable);
        self.binders.push(FrameBinder {
            type_,
            mark,
            variable,
        });
        Ok(())
    }

    /// What the binder at `position` mentions among those before it,
    /// directly or through one it mentions, in the order of the frame.
    pub(crate) fn mentioned_before(
        &self,
        work: &mut Work<'_>,
        position: usize,
    ) -> Result<Vec<usize>, Wrong> {
        let mut whole: Vec<Vec<usize>> = Vec::with_capacity(position + 1);
        for at in 0..=position {
            let mut closed: Vec<usize> = Vec::new();
            for before in 0..at {
                let Node::Waits {
                    head: Head::Variable(level),
                    ..
                } = self.reader.store().node(self.binders[before].variable)
                else {
                    return Err(Wrong::Malformed);
                };
                if self
                    .reader
                    .names_variable(work, self.binders[at].type_, level)?
                {
                    closed.extend(whole[before].iter().copied());
                    closed.push(before);
                }
            }
            closed.sort_unstable();
            closed.dedup();
            whole.push(closed);
        }
        Ok(whole.pop().unwrap_or_default())
    }
}

/// The mark of each binder of the form of a closure.
fn binder_marks(reader: Reader<'_, '_>, closure: Closure) -> Vec<Option<Class>> {
    (0..reader.binders(closure))
        .map(|index| reader.binder_mark(closure, index))
        .collect()
}
