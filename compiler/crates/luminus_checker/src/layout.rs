//! `layout(T)`: the layout of a type as data (`language/memory.md`,
//! Layout; `language/compilation.md`, Layout), and whether a value of a
//! type is held in the program, which the layout reads.
//!
//! **The call.** `layout` is a declared function the block states
//! (`Known::Layout`); a call of it at a type is computed where a head is
//! read (`number_values.rs`, `computed`), to the constructors of
//! `Layout`. `size` and `align` are definitions of the library over that
//! value, so they compute with it, and are atoms of decided arithmetic
//! where it is stuck. At the call itself, `Array(T, n)` is
//! `.Array(layout(T), n)` and `Unaligned(T)` is `.Unaligned(layout(T))`
//! whatever `T` and `n` are; inside a record the element is laid out,
//! since its size gives the offsets.
//!
//! **The rows.** A sort, and a type whose values are not in the program,
//! is `.Record(.Erased(.End), 0, 1)`; a function type that runs is
//! `.Scalar(.Code, 8, 8)`; a former of the backend's table is its row,
//! and an integer of closed sign and width a number of its bytes. A tuple
//! type and a `type` of one constructor are a record: each field with
//! bytes at the next offset its alignment divides, the size rounded up to
//! the largest alignment; a field is erased where it is held at `ghost`
//! or `tracked`, or where its type is not in the program at the
//! parameters of its `type` as declared. A `type` of no constructor is
//! `.Record(.End, 0, 1)`.
//!
//! It is stuck at a type variable, a sign or width not closed, a count of
//! an array inside a record that is not closed, a declared type the table
//! does not hold, a size of `2^64` bytes or more, and a `type` asked
//! inside its own layout. A `type` of several constructors waits on which
//! of them can be built and whether it needs a tag (`language/theory.md`,
//! rule 5; `language/proofs.md`, No size), the feature of type
//! properties, and so does a type whose class is not read here.
//!
//! **Held in the program** (`language/theory.md`, The class), read off
//! the type as applied: a declared former or a `type` by the class its
//! sort is marked with; a `type` of no mark in the program where a field
//! of it is, at its arguments, a token where a field is one, `ghost`
//! otherwise, and `ghost` where it is met again inside its own reading; a
//! tuple type by its fields; a function type in the program where it
//! runs; a sort `ghost`; anything that waits by the class of its sort,
//! `Type` counting as in the program. A `type` with a token field and
//! several constructors may need a tag, and is not read here.
//!
//! Time: O(the nodes of the layout), each a step; a `type` read again at
//! each record that holds it. Space: one value for each node.

use luminus_structures::natural;
use luminus_terms::{Class, Declaration, Kind, Known, Member, Read as _, Table};

use crate::evaluate::{Reader, Work};
use crate::number_values::NumberType;
use crate::values::{Closure, Elimination, Global, Head, Instance, Node, Spine, Value};
use crate::world::{Missing, Wrong};

/// The bytes of a word of the target.
const WORD: u64 = 8;

/// How the values of a type are held: in the program, as a token, or not
/// at all (`ghost`, a proposition, a sort).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Held {
    Program,
    Token,
    Ghost,
}

/// What a layout stopped at: a value not known, or a feature the checker
/// does not have yet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stop {
    Stuck,
    Missing(Missing),
}

/// A layout found: its value, size and alignment.
#[derive(Clone, Copy)]
struct Laid {
    value: Value,
    size: u64,
    align: u64,
}

/// What a layout is written with: the constructors of
/// `Layout` and of the kind of a scalar, the flag of a number and the
/// `Natural`.
#[derive(Clone, Copy)]
struct Words<'a> {
    layout: (Global, Instance, &'a [Member]),
    kind: (Global, Instance, &'a [Member]),
    flag: (Global, Instance, &'a [Member]),
    natural: Global,
}

/// The constructors of `Layout` this module builds and reads, in the
/// order `language/memory.md`, Layout, declares them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LayoutLink {
    Scalar,
    Array,
    Unaligned,
    Record,
    Field,
    Erased,
    End,
}

/// The constructors of the kind of a scalar, in the order they are
/// declared.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ScalarKind {
    Number,
    Byte,
    Address,
    Code,
}

type Laying = Result<Laid, Stop>;

impl<'w, 'b> Reader<'w, 'b> {
    /// A call of the member stated `layout` at `type_`, computed; none
    /// where it is stuck.
    pub(crate) fn layout_call(
        self,
        work: &mut Work<'_>,
        call: (Global, Instance),
        type_: Value,
    ) -> Result<Option<Value>, Wrong> {
        Ok(self.layout_of(work, call, type_)?.ok())
    }

    /// What a call of `layout` at `type_` stops at, where it stops.
    pub(crate) fn layout_stop(
        self,
        work: &mut Work<'_>,
        call: (Global, Instance),
        type_: Value,
    ) -> Result<Option<Stop>, Wrong> {
        Ok(self.layout_of(work, call, type_)?.err())
    }

    fn layout_of(
        self,
        work: &mut Work<'_>,
        call: (Global, Instance),
        type_: Value,
    ) -> Result<Result<Value, Stop>, Wrong> {
        let store = self.store();
        let Some(words) = self.layout_words(work, call)? else {
            return Ok(Err(Stop::Stuck));
        };
        // An array and `Unaligned` hold the call at what they hold.
        if let Some((_, _, Known::Former { table, .. }, arguments)) =
            self.table_former(work, type_)?
            && self.held_as(work, type_)? == Some(Held::Program)
        {
            let at = |of: Value| {
                store.value(Node::Waits {
                    head: Head::Global(call.0, call.1),
                    spine: store.extend(Spine::NONE, Elimination::Apply(store.values(&[of]))),
                })
            };
            match (table, &arguments[..]) {
                (Some(Table::Array), [held, count]) => {
                    return Ok(Ok(self.node(
                        words.layout,
                        LayoutLink::Array as usize,
                        &[at(*held), *count],
                    )));
                }
                (Some(Table::Unaligned), [inner]) => {
                    return Ok(Ok(self.node(
                        words.layout,
                        LayoutLink::Unaligned as usize,
                        &[at(*inner)],
                    )));
                }
                _ => {}
            }
        }
        Ok(self
            .laid(work, words, type_, &mut Vec::new())?
            .map(|laid| laid.value))
    }

    /// `Layout`, the kind of a scalar, its flag and the `Natural`, read
    /// off the declared type of `layout` and the fields of `.Scalar`.
    fn layout_words(
        self,
        work: &mut Work<'_>,
        call: (Global, Instance),
    ) -> Result<Option<Words<'w>>, Wrong> {
        let declared = self.declared_type(work, call.0, call.1)?;
        let (_, result) = self.ends_in(work, declared)?;
        let Some(layout) = self.former_and_constructors(result) else {
            return Ok(None);
        };
        let Some(scalar) = self.constructor_binders(work, layout, LayoutLink::Scalar as usize)?
        else {
            return Ok(None);
        };
        let [kind, size, ..] = scalar[..] else {
            return Ok(None);
        };
        let (Some(kind), Some(natural)) = (
            self.former_and_constructors(kind),
            self.former_and_constructors(size),
        ) else {
            return Ok(None);
        };
        let Some(number) = self.constructor_binders(work, kind, ScalarKind::Number as usize)?
        else {
            return Ok(None);
        };
        let Some(flag) = number
            .first()
            .and_then(|flag| self.former_and_constructors(*flag))
        else {
            return Ok(None);
        };
        if layout.2.len() <= LayoutLink::End as usize
            || kind.2.len() <= ScalarKind::Code as usize
            || flag.2.len() != 2
        {
            return Ok(None);
        }
        Ok(Some(Words {
            layout,
            kind,
            flag,
            natural: natural.0,
        }))
    }

    /// A `type` of no argument at its weak head, with its constructors.
    fn former_and_constructors(self, value: Value) -> Option<(Global, Instance, &'w [Member])> {
        let (global, instance, arguments) = self.rigid_parts(value)?;
        if !arguments.is_empty() {
            return None;
        }
        let constructors = self.world.source(global.source).constructors(global.member);
        Some((global, instance, constructors))
    }

    /// The types of the fields of a constructor of a `type` of no
    /// binder, each at its weak head, read where none names another.
    fn constructor_binders(
        self,
        work: &mut Work<'_>,
        (former, instance, constructors): (Global, Instance, &[Member]),
        number: usize,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let Some(member) = constructors.get(number) else {
            return Ok(None);
        };
        let constructor = Global {
            source: former.source,
            member: *member,
        };
        let declared = self.declared_type(work, constructor, instance)?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        let unnamed = self.store().variable(u32::MAX);
        let mut types = Vec::new();
        for index in 0..self.binders(closure) {
            let before = vec![unnamed; index];
            let type_ = self.binder_type(work, closure, &before)?;
            types.push(self.weak_head(work, type_)?);
        }
        Ok(Some(types))
    }

    /// The constructor at `number` of a `type` of no binder applied.
    fn node(
        self,
        (former, instance, constructors): (Global, Instance, &[Member]),
        number: usize,
        fields: &[Value],
    ) -> Value {
        let constructor = Global {
            source: former.source,
            member: constructors[number],
        };
        self.constructed(constructor, instance, fields)
    }

    fn number(self, words: Words<'_>, number: u64) -> Value {
        self.natural_number(words.natural, &natural::from_word(number))
    }

    /// `.Scalar(kind, size, size)`.
    fn scalar(self, words: Words<'_>, kind: usize, signed: Option<bool>, size: u64) -> Laid {
        let fields: Vec<Value> = signed
            .map(|signed| self.node(words.flag, usize::from(!signed), &[]))
            .into_iter()
            .collect();
        let kind = self.node(words.kind, kind, &fields);
        let bytes = self.number(words, size);
        Laid {
            value: self.node(
                words.layout,
                LayoutLink::Scalar as usize,
                &[kind, bytes, bytes],
            ),
            size,
            align: size,
        }
    }

    /// The record of no byte: of a type not in the program, with its one
    /// link `.Erased(.End)`, or of a `type` of no constructor.
    fn empty(self, words: Words<'_>, erased: bool) -> Laid {
        let mut fields = self.node(words.layout, LayoutLink::End as usize, &[]);
        if erased {
            fields = self.node(words.layout, LayoutLink::Erased as usize, &[fields]);
        }
        let (zero, one) = (self.number(words, 0), self.number(words, 1));
        Laid {
            value: self.node(
                words.layout,
                LayoutLink::Record as usize,
                &[fields, zero, one],
            ),
            size: 0,
            align: 1,
        }
    }

    /// The layout of a type; the `type`s whose layout asks this one are
    /// `in_work`.
    fn laid(
        self,
        work: &mut Work<'_>,
        words: Words<'_>,
        type_: Value,
        in_work: &mut Vec<Global>,
    ) -> Result<Laying, Wrong> {
        work.nested(|work| self.laid_here(work, words, type_, in_work))
    }

    fn laid_here(
        self,
        work: &mut Work<'_>,
        words: Words<'_>,
        type_: Value,
        in_work: &mut Vec<Global>,
    ) -> Result<Laying, Wrong> {
        work.step()?;
        let store = self.store();
        let type_ = self.weak_head(work, type_)?;
        match self.held_as(work, type_)? {
            Some(Held::Ghost | Held::Token) => return Ok(Ok(self.empty(words, true))),
            Some(Held::Program) => {}
            None if matches!(store.node(type_), Node::Waits { .. }) => return Ok(Err(Stop::Stuck)),
            None => return Ok(Err(Stop::Missing(Missing::Judgment))),
        }
        match store.node(type_) {
            Node::FunctionType {
                kind: Kind::Runs, ..
            } => Ok(Ok(self.scalar(
                words,
                ScalarKind::Code as usize,
                None,
                WORD,
            ))),
            Node::TupleType(closure) => self.record(work, words, closure, &[], None, in_work),
            _ => match self.applied(type_) {
                Some((global, instance, arguments)) => {
                    self.laid_former(work, words, (global, instance), &arguments, in_work)
                }
                None => Ok(Err(Stop::Stuck)),
            },
        }
    }

    /// The layout of a former applied to its arguments.
    fn laid_former(
        self,
        work: &mut Work<'_>,
        words: Words<'_>,
        (global, instance): (Global, Instance),
        arguments: &[Value],
        in_work: &mut Vec<Global>,
    ) -> Result<Laying, Wrong> {
        match (self.known(global), arguments) {
            (Some(Known::FixedInteger { .. }), _) => {
                let type_ = self.apply(work, self.mention(global, instance)?, arguments)?;
                return Ok(match self.number_type(work, type_)? {
                    NumberType::Fixed { signed, bits } => Ok(self.scalar(
                        words,
                        ScalarKind::Number as usize,
                        Some(signed),
                        u64::from(bits / 8),
                    )),
                    _ => Err(Stop::Stuck),
                });
            }
            (Some(Known::Former { table, .. }), _) => {
                return Ok(match (table, arguments) {
                    (Some(Table::Byte), []) => {
                        Ok(self.scalar(words, ScalarKind::Byte as usize, None, 1))
                    }
                    (Some(Table::Address), [_]) => {
                        Ok(self.scalar(words, ScalarKind::Address as usize, None, WORD))
                    }
                    (Some(Table::Array), [held, count]) => {
                        let count_head = self.weak_head(work, *count)?;
                        let Node::Natural { magnitude, .. } = self.store().node(count_head) else {
                            return Ok(Err(Stop::Stuck));
                        };
                        let Some(count_word) = natural::to_word(self.store().words(magnitude))
                        else {
                            return Ok(Err(Stop::Stuck));
                        };
                        let element = match self.laid(work, words, *held, in_work)? {
                            Ok(element) => element,
                            Err(stop) => return Ok(Err(stop)),
                        };
                        match element.size.checked_mul(count_word) {
                            Some(size) => Ok(Laid {
                                value: self.node(
                                    words.layout,
                                    LayoutLink::Array as usize,
                                    &[element.value, *count],
                                ),
                                size,
                                align: element.align,
                            }),
                            None => Err(Stop::Stuck),
                        }
                    }
                    (Some(Table::Unaligned), [inner]) => {
                        match self.laid(work, words, *inner, in_work)? {
                            Ok(inner) => Ok(Laid {
                                value: self.node(
                                    words.layout,
                                    LayoutLink::Unaligned as usize,
                                    &[inner.value],
                                ),
                                size: inner.size,
                                align: 1,
                            }),
                            Err(stop) => Err(stop),
                        }
                    }
                    (Some(Table::Float), [precision]) => {
                        let precision = self.weak_head(work, *precision)?;
                        match self.constructor_number(precision) {
                            Some(0) => {
                                Ok(self.scalar(words, ScalarKind::Number as usize, Some(false), 4))
                            }
                            Some(1) => Ok(self.scalar(
                                words,
                                ScalarKind::Number as usize,
                                Some(false),
                                WORD,
                            )),
                            _ => Err(Stop::Stuck),
                        }
                    }
                    _ => Err(Stop::Stuck),
                });
            }
            _ => {}
        }
        let Some(Declaration::Former { parameters, .. }) = self.declaration(global) else {
            // A declared type the table does not hold.
            return Ok(Err(Stop::Stuck));
        };
        if in_work.contains(&global) {
            return Ok(Err(Stop::Stuck));
        }
        let constructors = self.world.source(global.source).constructors(global.member);
        let laid = match constructors {
            [] => Ok(self.empty(words, false)),
            [constructor] => {
                in_work.push(global);
                let constructor = Global {
                    source: global.source,
                    member: *constructor,
                };
                let laid = self.constructor_record(
                    work,
                    words,
                    (global, instance, parameters as usize),
                    constructor,
                    arguments,
                    in_work,
                );
                in_work.pop();
                laid?
            }
            _ => Err(Stop::Missing(Missing::Judgment)),
        };
        Ok(laid)
    }

    /// A value of `Layout` at its weak head: the link it is and its
    /// fields; none where it is no link this module reads.
    pub(crate) fn layout_link(
        self,
        work: &mut Work<'_>,
        value: Value,
    ) -> Result<Option<(LayoutLink, Vec<Value>)>, Wrong> {
        let value = self.weak_head(work, value)?;
        let Some((_, _, fields)) = self.rigid_parts(value) else {
            return Ok(None);
        };
        let link = match self.constructor_number(value) {
            Some(0) => LayoutLink::Scalar,
            Some(1) => LayoutLink::Array,
            Some(2) => LayoutLink::Unaligned,
            Some(3) => LayoutLink::Record,
            Some(4) => LayoutLink::Field,
            Some(5) => LayoutLink::Erased,
            Some(6) => LayoutLink::End,
            _ => return Ok(None),
        };
        Ok(Some((link, fields)))
    }

    /// The number of the constructor a value is of, at its weak head.
    pub(crate) fn constructor_number(self, value: Value) -> Option<u32> {
        let (global, _, _) = self.rigid_parts(value)?;
        match self.world.source(global.source).declaration(global.member) {
            Some(Declaration::Constructor { number, .. }) => Some(number),
            _ => None,
        }
    }

    /// The record of a constructor of a `type` at its arguments, each
    /// field's class read at the parameters as declared.
    fn constructor_record(
        self,
        work: &mut Work<'_>,
        words: Words<'_>,
        (former, instance, parameters): (Global, Instance, usize),
        constructor: Global,
        arguments: &[Value],
        in_work: &mut Vec<Global>,
    ) -> Result<Laying, Wrong> {
        let declared = self.declared_type(work, constructor, instance)?;
        // A constructor of no binder is a record of no field.
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(Ok(self.empty(words, false)));
        };
        let Some(given) = arguments.get(..parameters) else {
            return Err(Wrong::Malformed);
        };
        // The parameters as declared: the binders of the former's type.
        let former_type = self.declared_type(work, former, instance)?;
        let former_type = self.weak_head(work, former_type)?;
        let mut declared_reader = self;
        let mut declared_values = Vec::with_capacity(parameters);
        if let Node::FunctionType {
            closure: former_closure,
            ..
        } = self.store().node(former_type)
        {
            for _ in 0..parameters {
                let type_ = declared_reader.binder_type(work, former_closure, &declared_values)?;
                let (inside, variable) = declared_reader.bound(type_);
                declared_reader = inside;
                declared_values.push(variable);
            }
        }
        if declared_values.len() != parameters {
            return Err(Wrong::Malformed);
        }
        self.record(
            work,
            words,
            closure,
            given,
            Some((declared_reader, declared_values)),
            in_work,
        )
    }

    /// The record of the binders of `closure` past `given`, each field's
    /// class read at `declared` where it is given, the binders before it
    /// new variables there.
    fn record(
        self,
        work: &mut Work<'_>,
        words: Words<'_>,
        closure: Closure,
        given: &[Value],
        declared: Option<(Reader<'w, 'b>, Vec<Value>)>,
        in_work: &mut Vec<Global>,
    ) -> Result<Laying, Wrong> {
        let marks: Vec<Option<Class>> = match self.world.source(closure.source).form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::TupleType { binders } => (0..binders.len())
                .map(|index| binders.get(index).mark)
                .collect(),
            _ => return Err(Wrong::Malformed),
        };
        let mut reader = self;
        let mut values = given.to_vec();
        let mut declared = declared;
        let mut fields: Vec<Option<Laid>> = Vec::new();
        for mark in marks.iter().skip(given.len()) {
            let type_ = reader.binder_type(work, closure, &values)?;
            let class_type = match &declared {
                Some((declared_reader, declared_values)) => {
                    declared_reader.binder_type(work, closure, declared_values)?
                }
                None => type_,
            };
            let erased = match mark {
                Some(Class::Ghost | Class::Tracked) => true,
                _ => {
                    let class_reader = declared.as_ref().map_or(reader, |(at, _)| *at);
                    match class_reader.held_as(work, class_type)? {
                        Some(held) => held != Held::Program,
                        None => return Ok(Err(Stop::Missing(Missing::Judgment))),
                    }
                }
            };
            if erased {
                fields.push(None);
            } else {
                match reader.laid(work, words, type_, in_work)? {
                    Ok(laid) => fields.push(Some(laid)),
                    Err(stop) => return Ok(Err(stop)),
                }
            }
            let (inside, variable) = reader.bound(type_);
            reader = inside;
            values.push(variable);
            if let Some((declared_reader, declared_values)) = &mut declared {
                let (inside, variable) = declared_reader.bound(class_type);
                *declared_reader = inside;
                declared_values.push(variable);
            }
        }
        let mut offset = 0u64;
        let mut align = 1u64;
        let mut offsets = Vec::with_capacity(fields.len());
        for field in &fields {
            let Some(field) = field else {
                offsets.push(0);
                continue;
            };
            let Some(at) = round_up(offset, field.align) else {
                return Ok(Err(Stop::Stuck));
            };
            offsets.push(at);
            let Some(end) = at.checked_add(field.size) else {
                return Ok(Err(Stop::Stuck));
            };
            offset = end;
            align = align.max(field.align);
        }
        let Some(size) = round_up(offset, align) else {
            return Ok(Err(Stop::Stuck));
        };
        let mut chain = self.node(words.layout, LayoutLink::End as usize, &[]);
        for (field, at) in fields.iter().zip(&offsets).rev() {
            work.step()?;
            chain = match field {
                Some(field) => {
                    let at = self.number(words, *at);
                    self.node(
                        words.layout,
                        LayoutLink::Field as usize,
                        &[at, field.value, chain],
                    )
                }
                None => self.node(words.layout, LayoutLink::Erased as usize, &[chain]),
            };
        }
        let (size_value, align_value) = (self.number(words, size), self.number(words, align));
        Ok(Ok(Laid {
            value: self.node(
                words.layout,
                LayoutLink::Record as usize,
                &[chain, size_value, align_value],
            ),
            size,
            align,
        }))
    }

    /// How the values of a type are held (the module's head); none where
    /// it is not read here.
    pub(crate) fn held_as(self, work: &mut Work<'_>, type_: Value) -> Result<Option<Held>, Wrong> {
        self.held_among(work, type_, &mut Vec::new())
    }

    fn held_among(
        self,
        work: &mut Work<'_>,
        type_: Value,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Held>, Wrong> {
        work.nested(|work| self.held_here(work, type_, in_work))
    }

    fn held_here(
        self,
        work: &mut Work<'_>,
        type_: Value,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Held>, Wrong> {
        work.step()?;
        let store = self.store();
        let type_ = self.weak_head(work, type_)?;
        match store.node(type_) {
            Node::Sort { .. } => Ok(Some(Held::Ghost)),
            Node::FunctionType { kind, .. } => Ok(Some(if kind == Kind::Runs {
                Held::Program
            } else {
                Held::Ghost
            })),
            Node::TupleType(closure) => self.held_by_fields(work, closure, &[], in_work),
            Node::Rigid { .. } | Node::Waits { .. } if self.held_by_former(type_) => {
                let Some((global, instance, arguments)) = self.applied(type_) else {
                    return Ok(None);
                };
                match (self.known(global), &arguments[..]) {
                    (Some(Known::FixedInteger { .. }), _) => return Ok(Some(Held::Program)),
                    (
                        Some(Known::Former {
                            table: Some(Table::Array),
                            ..
                        }),
                        [held, count],
                    ) => {
                        let count = self.weak_head(work, *count)?;
                        if let Node::Natural { magnitude, .. } = store.node(count)
                            && store.words(magnitude).is_empty()
                        {
                            return Ok(Some(Held::Program));
                        }
                        return self.held_among(work, *held, in_work);
                    }
                    (Some(Known::Former { table: Some(_), .. }), _) => {
                        return Ok(Some(Held::Program));
                    }
                    _ => {}
                }
                let declared = self.declared_type(work, global, instance)?;
                let (_, sort) = self.ends_in(work, declared)?;
                let Node::Sort { class, .. } = store.node(sort) else {
                    return Ok(None);
                };
                match (class, self.declaration(global)) {
                    (Some(class), _) => Ok(Some(held_of_class(class))),
                    (None, Some(Declaration::Former { parameters, .. })) => self
                        .held_by_constructors(
                            work,
                            (global, instance),
                            &arguments,
                            parameters,
                            in_work,
                        ),
                    (None, _) => Ok(None),
                }
            }
            Node::Waits { .. } => {
                let Some(sort) = self.type_of(work, type_)? else {
                    return Ok(None);
                };
                let sort = self.weak_head(work, sort)?;
                Ok(match store.node(sort) {
                    Node::Sort { class: None, .. } => Some(Held::Program),
                    Node::Sort {
                        class: Some(class), ..
                    } => Some(held_of_class(class)),
                    _ => None,
                })
            }
            _ => Ok(None),
        }
    }

    /// Whether a type at its weak head is read by its former: a `type`
    /// applied, or a declared former the block states it knows.
    fn held_by_former(self, type_: Value) -> bool {
        match self.store().node(type_) {
            Node::Rigid { .. } => true,
            _ => self.applied(type_).is_some_and(|(global, _, _)| {
                matches!(
                    self.known(global),
                    Some(Known::Former { .. } | Known::FixedInteger { .. })
                )
            }),
        }
    }

    /// How a `type` of no mark is held, by the fields of its
    /// constructors at its arguments.
    fn held_by_constructors(
        self,
        work: &mut Work<'_>,
        (former, instance): (Global, Instance),
        arguments: &[Value],
        parameters: u32,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Held>, Wrong> {
        if in_work.contains(&former) {
            return Ok(Some(Held::Ghost));
        }
        let Some(given) = arguments.get(..parameters as usize) else {
            return Err(Wrong::Malformed);
        };
        let constructors = self.world.source(former.source).constructors(former.member);
        in_work.push(former);
        let mut held = Some(Held::Ghost);
        for member in constructors {
            let constructor = Global {
                source: former.source,
                member: *member,
            };
            let declared = self.declared_type(work, constructor, instance)?;
            // A constructor of no binder has no field.
            let Node::FunctionType { closure, .. } = self.store().node(declared) else {
                continue;
            };
            let fields = self.held_by_fields(work, closure, given, in_work);
            held = match (held, fields) {
                (_, Err(wrong)) => {
                    in_work.pop();
                    return Err(wrong);
                }
                (Some(Held::Program), _) | (_, Ok(Some(Held::Program))) => Some(Held::Program),
                (None, _) | (_, Ok(None)) => None,
                (Some(Held::Token), _) | (_, Ok(Some(Held::Token))) => Some(Held::Token),
                (Some(Held::Ghost), Ok(Some(Held::Ghost))) => Some(Held::Ghost),
            };
        }
        in_work.pop();
        // A token used once in a `type` of several constructors may need a
        // tag, which puts it in the program.
        if held == Some(Held::Token) && constructors.len() > 1 {
            return Ok(None);
        }
        Ok(held)
    }

    /// How the binders of `closure` past `given` hold their values, each
    /// as its mark holds it: in the program where one is, a token where
    /// one is, and not at all otherwise.
    fn held_by_fields(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        given: &[Value],
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Held>, Wrong> {
        let marks: Vec<Option<Class>> = match self.world.source(closure.source).form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::TupleType { binders } => (0..binders.len())
                .map(|index| binders.get(index).mark)
                .collect(),
            _ => return Err(Wrong::Malformed),
        };
        let mut reader = self;
        let mut values = given.to_vec();
        let mut held = Some(Held::Ghost);
        for mark in marks.iter().skip(given.len()) {
            let type_ = reader.binder_type(work, closure, &values)?;
            let field = match mark {
                Some(Class::Ghost | Class::Proposition) => Some(Held::Ghost),
                Some(Class::Tracked) => Some(Held::Token),
                _ => reader.held_among(work, type_, in_work)?,
            };
            held = match (held, field) {
                (Some(Held::Program), _) | (_, Some(Held::Program)) => Some(Held::Program),
                (None, _) | (_, None) => None,
                (Some(Held::Token), _) | (_, Some(Held::Token)) => Some(Held::Token),
                (Some(Held::Ghost), Some(Held::Ghost)) => Some(Held::Ghost),
            };
            let (inside, variable) = reader.bound(type_);
            reader = inside;
            values.push(variable);
        }
        Ok(held)
    }
}

/// How a class marked on a sort holds its values.
fn held_of_class(class: Class) -> Held {
    match class {
        Class::Free | Class::Linear => Held::Program,
        Class::Tracked => Held::Token,
        Class::Ghost | Class::Proposition => Held::Ghost,
    }
}

/// `value` rounded up to a multiple of `align`; none past `2^64`.
fn round_up(value: u64, align: u64) -> Option<u64> {
    let left = value.checked_rem(align)?;
    if left == 0 {
        Some(value)
    } else {
        value.checked_add(align - left)
    }
}
