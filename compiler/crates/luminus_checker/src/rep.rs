//! `rep(T, value)`: a value seen through the layout of its type
//! (`language/memory.md`, Layout).
//!
//! `rep` is a declared function the block states (`Known::Rep`, with
//! `layout` beside it); a call of it is computed where a head is read
//! (`number_values.rs`, `computed`), by `layout(T)` (`layout.rs`):
//!
//! - an integer is `fixed_integer_bytes(sign, width, x)`, an address
//!   `address_rep(T, at)` and an array `rep_cells(T, cells)`, whatever
//!   the value: each the definition the block states it reads as that
//!   word of this `rep` (`Stating::RepWord`). A word whose type at these
//!   arguments is not the type `rep` states, by shape, is no answer;
//! - a `Byte` is the list of itself, the `List` of the type `rep` states;
//! - a record is the tuple `(head, tail)` of `rep` of each field with
//!   bytes, along the links of its layout, ending in the one value of the
//!   `Unit` the type ends in; an erased field gives nothing;
//! - a value of `Unaligned(T)` is `rep` of its `unpack` at `T`, the member
//!   the block states it reads as `unpack` of that former;
//! - a value of several constructors (`.Tagged`, `.Untagged`, `.Niche`) is
//!   the `rep` of its constructor's record inside an `.Error` for each
//!   record before it, and `.Ok` of it but for the last, which stands
//!   alone: the chain of `Result`s the type `rep` states.
//!
//! It is stuck where the layout is, at a float, at code, and where the
//! block states no word it needs.
//!
//! Time: O(the links of the layout read), each field a call of `rep`
//! that waits until it is opened. Space: a value for each link.

use luminus_terms::{Known, Read as _, RepWord, Stating, Table, Target};

use crate::convert::{Comparison, Converting, Levels};
use crate::evaluate::Reader;
use crate::layout::LayoutLink;
use crate::values::{Elimination, Global, Head, Instance, Node, Spine, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

impl<'w, 'b> Reader<'w, 'b> {
    /// A call of the member stated `rep` at a type and a value, computed;
    /// none where it is stuck.
    pub(crate) fn rep_call(
        self,
        work: &mut Work<'_>,
        rep: (Global, Instance),
        layout: Target,
        [type_, value]: [Value; 2],
    ) -> Result<Option<Value>, Wrong> {
        let layout = self.global(rep.0.source, rep.1, layout, None);
        let Some(laid) = self.layout_call(work, layout, type_)? else {
            return Ok(None);
        };
        let declared = self.declared_type(work, rep.0, rep.1)?;
        let Node::FunctionType { closure, .. } =
            self.store().node(self.weak_head(declared).driven(work)?)
        else {
            return Ok(None);
        };
        let result = self.result(closure, &[type_, value]).driven(work)?;
        let type_ = self.weak_head(type_).driven(work)?;
        let applied = self.applied(type_);
        let table = applied
            .as_ref()
            .and_then(|(former, _, _)| match self.known(*former) {
                Some(Known::Former { table, .. }) => table,
                _ => None,
            });
        let Some((link, fields)) = self.layout_link(work, laid)? else {
            return Ok(None);
        };
        match (link, table, applied) {
            (LayoutLink::Scalar, None, Some((former, _, arguments)))
                if matches!(self.known(former), Some(Known::FixedInteger { .. })) =>
            {
                let [sign, width] = arguments[..] else {
                    return Ok(None);
                };
                self.rep_word(work, rep, RepWord::Integer, &[sign, width, value], result)
            }
            (LayoutLink::Scalar, Some(Table::Address), Some((_, _, arguments))) => {
                let [pointed] = arguments[..] else {
                    return Ok(None);
                };
                self.rep_word(work, rep, RepWord::Address, &[pointed, value], result)
            }
            (LayoutLink::Scalar, Some(Table::Byte), _) => {
                // `List(Byte)`: the list of the byte alone.
                let result = self.weak_head(result).driven(work)?;
                let Some((list, instance, items)) = self.rigid_parts(result) else {
                    return Ok(None);
                };
                let constructors = self.world.source(list.source).constructors(list.member);
                let (Some(Known::List), [empty, prepend], [byte]) =
                    (self.known(list), constructors, &items[..])
                else {
                    return Ok(None);
                };
                let at = |member| Global {
                    source: list.source,
                    member,
                };
                let end = self.constructed(at(*empty), instance, &[*byte]);
                Ok(Some(self.constructed(
                    at(*prepend),
                    instance,
                    &[*byte, value, end],
                )))
            }
            (LayoutLink::Array, Some(Table::Array), Some((_, _, arguments))) => {
                let [element, _] = arguments[..] else {
                    return Ok(None);
                };
                self.rep_word(work, rep, RepWord::Cells, &[element, value], result)
            }
            (LayoutLink::Unaligned, Some(Table::Unaligned), Some((former, _, arguments))) => {
                let [inner] = arguments[..] else {
                    return Ok(None);
                };
                let Some((unpack, instance)) = self.world.rules.as_ref().ok().and_then(|rules| {
                    rules.stated(Stating::Packing { packs: false }, Some(former))
                }) else {
                    return Ok(None);
                };
                let unpacked = self
                    .apply_slice(self.mention(unpack, instance)?, &[inner, value])
                    .driven(work)?;
                Ok(Some(self.rep_at(rep, inner, unpacked)))
            }
            (LayoutLink::Record, _, _) => {
                let [chain, ..] = fields[..] else {
                    return Err(Wrong::Malformed);
                };
                self.record_rep(work, rep, type_, value, chain, result)
            }
            (LayoutLink::Tagged | LayoutLink::Untagged | LayoutLink::Niche, _, _) => {
                let Some(chain) = fields.first() else {
                    return Err(Wrong::Malformed);
                };
                self.choice_rep(work, rep, type_, value, *chain, result)
            }
            _ => Ok(None),
        }
    }

    /// The call `rep(type_, value)`, waiting.
    fn rep_at(self, (rep, instance): (Global, Instance), type_: Value, value: Value) -> Value {
        let store = self.store();
        store.value(Node::Waits {
            head: Head::Global(rep, instance),
            spine: store.extend(
                Spine::NONE,
                Elimination::Apply(store.values(&[type_, value])),
            ),
        })
    }

    /// `rep` of a record: the tuple of `rep` of each field with bytes,
    /// along the links of its layout, read in a loop.
    fn record_rep(
        self,
        work: &mut Work<'_>,
        rep: (Global, Instance),
        type_: Value,
        value: Value,
        chain: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some((closure, mut given)) = self.record_closure_at(work, type_, Some(value))? else {
            return Ok(None);
        };
        let mut heads = Vec::new();
        let mut chain = chain;
        let mut result = result;
        let mut position = 0;
        let unit = loop {
            work.step()?;
            let Some((link, links)) = self.layout_link(work, chain)? else {
                return Ok(None);
            };
            match (link, &links[..]) {
                (LayoutLink::End, []) => {
                    let result = self.weak_head(result).driven(work)?;
                    let Some((unit, instance, _)) = self.rigid_parts(result) else {
                        return Ok(None);
                    };
                    let (Some(Known::Unit), [constructor]) = (
                        self.known(unit),
                        self.world.source(unit.source).constructors(unit.member),
                    ) else {
                        return Ok(None);
                    };
                    let constructor = Global {
                        source: unit.source,
                        member: *constructor,
                    };
                    break self.constructed(constructor, instance, &[]);
                }
                (LayoutLink::Erased, [rest]) => {
                    given.push(self.project(value, position).driven(work)?);
                    position += 1;
                    chain = *rest;
                }
                (LayoutLink::Field, [_, _, rest]) => {
                    let field_type = self.binder_type(closure, &given).driven(work)?;
                    let field = self.project(value, position).driven(work)?;
                    given.push(field);
                    let head = self.rep_at(rep, field_type, field);
                    heads.push(head);
                    // `(head: Rep(layout), tail: Rep(rest))`.
                    let Node::TupleType(pair) =
                        self.store().node(self.weak_head(result).driven(work)?)
                    else {
                        return Ok(None);
                    };
                    if self.binders(pair) != 2 {
                        return Ok(None);
                    }
                    result = self.binder_type(pair, &[head]).driven(work)?;
                    position += 1;
                    chain = *rest;
                }
                _ => return Ok(None),
            }
        };
        let store = self.store();
        let mut tuple = unit;
        for head in heads.into_iter().rev() {
            tuple = store.value(Node::Tuple(store.values(&[head, tuple])));
        }
        Ok(Some(tuple))
    }

    /// `rep` of a value of a `type` of several constructors: down the
    /// chain of choices to the record of the constructor it is, inside an
    /// `.Error` for each record before it, and `.Ok` of its own record
    /// but for the last, which stands alone. None where the value is no
    /// constructor or the type `rep` states is no such chain.
    fn choice_rep(
        self,
        work: &mut Work<'_>,
        rep: (Global, Instance),
        type_: Value,
        value: Value,
        chain: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let value = self.weak_head(value).driven(work)?;
        let Some(number) = self.constructor_number(value) else {
            return Ok(None);
        };
        // The `Result`s around the record, from the outside in.
        let mut around: Vec<(Global, Instance, [Value; 2])> = Vec::new();
        let mut chain = chain;
        let mut result = result;
        let mut at = 0;
        let inner = loop {
            work.step()?;
            let Some((link, links)) = self.layout_link(work, chain)? else {
                return Ok(None);
            };
            match (link, &links[..]) {
                (LayoutLink::Last, [record]) if at == number => {
                    break self.chosen_rep(work, rep, (type_, value), *record, result)?;
                }
                (LayoutLink::Choice, [record, rest]) => {
                    let result_head = self.weak_head(result).driven(work)?;
                    let Some((sides, instance, sided)) = self.rigid_parts(result_head) else {
                        return Ok(None);
                    };
                    let [this, other] = sided[..] else {
                        return Ok(None);
                    };
                    if at == number {
                        let Some(own) =
                            self.chosen_rep(work, rep, (type_, value), *record, this)?
                        else {
                            return Ok(None);
                        };
                        break Some(self.side((sides, instance), 0, [this, other], own));
                    }
                    around.push((sides, instance, [this, other]));
                    chain = *rest;
                    result = other;
                    at += 1;
                }
                _ => return Ok(None),
            }
        };
        let Some(mut inner) = inner else {
            return Ok(None);
        };
        for (sides, instance, types) in around.into_iter().rev() {
            inner = self.side((sides, instance), 1, types, inner);
        }
        Ok(Some(inner))
    }

    /// `rep` of the record of the constructor a value is, laid out as
    /// `record`, a `.Record`.
    fn chosen_rep(
        self,
        work: &mut Work<'_>,
        rep: (Global, Instance),
        (type_, value): (Value, Value),
        record: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        match self.layout_link(work, record)? {
            Some((LayoutLink::Record, fields)) => match fields.first() {
                Some(chain) => self.record_rep(work, rep, type_, value, *chain, result),
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// The constructor `number` of the `type` of two constructors `sides`
    /// (`.Ok`, `.Error`), at its two types and a value.
    fn side(
        self,
        (sides, instance): (Global, Instance),
        number: usize,
        [this, other]: [Value; 2],
        value: Value,
    ) -> Value {
        let constructor = Global {
            source: sides.source,
            member: self.world.source(sides.source).constructors(sides.member)[number],
        };
        self.constructed(constructor, instance, &[this, other, value])
    }

    /// A word of `rep` at its arguments, where the block states it reads
    /// one and its type there is the one `rep` states.
    fn rep_word(
        self,
        work: &mut Work<'_>,
        (rep, _): (Global, Instance),
        word: RepWord,
        arguments: &[Value],
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some((read, instance)) = self
            .world
            .rules
            .as_ref()
            .ok()
            .and_then(|rules| rules.stated(Stating::RepWord(word), Some(rep)))
        else {
            return Ok(None);
        };
        let declared = self.declared_type(work, read, instance)?;
        let Node::FunctionType { closure, .. } =
            self.store().node(self.weak_head(declared).driven(work)?)
        else {
            return Ok(None);
        };
        if self.binders(closure) != arguments.len() {
            return Ok(None);
        }
        let gives = self.result(closure, arguments).driven(work)?;
        // The shape, not the levels: the word is read at the levels of the
        // mention the block states, whatever `rep` is called at.
        if !Converting::new(self, Levels::Aside).compare(
            work,
            self.depth,
            gives,
            result,
            Comparison::Same,
        )? {
            return Ok(None);
        }
        self.apply_slice(self.mention(read, instance)?, arguments)
            .driven(work)
            .map(Some)
    }
}
