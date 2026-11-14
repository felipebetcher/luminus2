//! `rep(T, value)`: a value seen through the layout of its type
//! (`language/memory.md`, Layout; the prelude, `rep`).
//!
//! **The rule.** `rep` is a declared function the block states
//! (`Known::Rep`, with `layout` beside it), and a call of it is read by
//! these rules where a rule that compares opens it (`equation.rs`,
//! `called_value`), as `layout` is. It reads `layout(T)`:
//!
//! - an integer is `fixed_integer_bytes(x)`, an address
//!   `address_rep(at)` and the cells of an array `rep_cells(cells)`,
//!   whatever the value: each a definition of the library stated
//!   `RepWord`, which the block in work states it read
//!   (`Run::rep_word`), since the two of `bytes.lus` are of a module the
//!   prelude cannot name. What a word gives is compared with the type
//!   `rep` states before it is given, so a word of another type is no
//!   answer;
//! - a `Byte` is the list of itself;
//! - a record is the tuple `(head, tail)` of `rep` of each field with
//!   bytes, in the order of the links of its layout, `Unit` at the end;
//!   an erased field gives nothing. Its fields are read by projection, or
//!   off the constructor the value is;
//! - a type of several constructors, where the value is one of them, is
//!   `.Error` once for each constructor before it, then `.Ok` of its
//!   record, the last one's record alone.
//!
//! It is stuck where the layout is, at a float, at `Unaligned`, at code,
//! where the value of a type of several constructors is no constructor,
//! and where the block states no word it needs.
//!
//! Time: O(the links of the layout read), each field a call of `rep`
//! that waits until it is opened. Space: a value for each link.

use luminus_terms::{Known, RepWord, Table};

use crate::rules::check::Check;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{Arguments, Elimination, Head, Mention, NeutralNode, RigidNode, Value};

/// The constructors of `Layout`, by number (`layout.rs`).
mod shape {
    pub(super) const SCALAR: u32 = 0;
    pub(super) const ARRAY: u32 = 1;
    pub(super) const RECORD: u32 = 3;
    pub(super) const FIELD: u32 = 4;
    pub(super) const ERASED: u32 = 5;
    pub(super) const END: u32 = 6;
    pub(super) const TAGGED: u32 = 7;
    pub(super) const UNTAGGED: u32 = 8;
    pub(super) const CHOICE: u32 = 9;
    pub(super) const LAST: u32 = 10;
    pub(super) const NICHE: u32 = 11;
}

/// The kinds of a scalar, by number.
mod scalar {
    pub(super) const NUMBER: u32 = 0;
    pub(super) const BYTE: u32 = 1;
    pub(super) const ADDRESS: u32 = 2;
}

/// A constructor's number, or a former, with the values it is given.
type Applied<H, U> = Option<(H, Vec<Value<U>>)>;

/// The fields of a constructor a value is, with its number.
type ConstructedFields<U> = Option<(Fields<U>, u32)>;

/// Where the fields of a record are read from.
#[derive(Clone, Copy)]
enum Fields<U> {
    /// By projection of the value.
    Projected(Value<U>),
    /// The arguments of a constructor, after its parameters.
    Given {
        constructor: Mention,
        arguments: Arguments,
        parameters: u32,
    },
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A call of `rep` at a type and a value, computed; none where it is
    /// stuck.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn rep_call(
        &mut self,
        member: RigidNode,
        runs: &[Arguments],
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let mut given = Vec::with_capacity(2);
        for run in runs {
            for position in 0..run.count {
                given.push(
                    self.state
                        .region
                        .value(run.start + position)
                        .ok_or(Wrong::Malformed)?,
                );
            }
        }
        let [type_, value] = given[..] else {
            return Ok(None);
        };
        let rep = self.state.region.rigid(RigidNode {
            mention: member.mention,
            arguments: None,
        });
        let Some(laid) = self.layout_of(member, type_)? else {
            return Ok(None);
        };
        let result = self.rep_type(member, type_, value)?;
        self.rep_of(member, rep, type_, value, laid, result)
    }

    /// `layout(T)` at its weak head, by the member stated beside `rep`.
    fn layout_of(
        &mut self,
        rep: RigidNode,
        type_: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Some(Known::Rep { layout }) = self.known_name(rep.global()) else {
            return Ok(None);
        };
        let layout = self.companion(rep.global(), layout)?;
        let layout = Value::Rigid(self.state.bare(layout)?);
        let arguments = self.state.run_of(&[type_]);
        let call = self
            .state
            .eliminate_value(&self.run, layout, Elimination::Apply(arguments))?;
        self.weak_head(call).map(Some)
    }

    /// The type `rep` states at a type and a value: `Rep(layout(T))`.
    fn rep_type(
        &mut self,
        rep: RigidNode,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let declared = self.state.declared_type(&self.run, rep.mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Err(Wrong::Malformed);
        };
        let mut telescope = self.telescope_of(closure)?;
        self.give(&mut telescope, type_)?;
        self.give(&mut telescope, value)?;
        self.result(&telescope)
    }

    /// The constructor of `Layout` a layout is, with its fields; none
    /// where it is stuck.
    fn link(&mut self, layout: Value<R::Unknown>) -> Result<Applied<u32, R::Unknown>, Wrong> {
        let layout = self.weak_head(layout)?;
        let Some((node, number)) = self.state.constructor_of(&self.run, layout)? else {
            return Ok(None);
        };
        let given = node.arguments.unwrap_or(Arguments::NONE);
        let mut fields = Vec::with_capacity(given.count as usize);
        for position in 0..given.count {
            fields.push(
                self.state
                    .region
                    .value(given.start + position)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(Some((number, fields)))
    }

    /// The former and the arguments of a type at its weak head.
    fn former_of(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<Applied<RigidNode, R::Unknown>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        let given = node.arguments.unwrap_or(Arguments::NONE);
        let mut arguments = Vec::with_capacity(given.count as usize);
        for position in 0..given.count {
            arguments.push(
                self.state
                    .region
                    .value(given.start + position)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(Some((node, arguments)))
    }

    /// `rep` of a value of a type whose layout is `laid`, of the type
    /// `result`.
    fn rep_of(
        &mut self,
        member: RigidNode,
        rep: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        laid: Value<R::Unknown>,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Some((number, fields)) = self.link(laid)? else {
            return Ok(None);
        };
        let Some((former, arguments)) = self.former_of(type_)? else {
            // A tuple type is a record.
            return match (number, &fields[..]) {
                (shape::RECORD, [chain, ..]) => {
                    self.record_rep(rep, type_, Fields::Projected(value), *chain, result)
                }
                _ => Ok(None),
            };
        };
        match (number, &fields[..]) {
            (shape::SCALAR, [kind, ..]) => {
                let Some((kind, _)) = self.link(*kind)? else {
                    return Ok(None);
                };
                let table = match self.known_name(former.global()) {
                    Some(Known::Former { table, .. }) => table,
                    _ => None,
                };
                match (kind, table) {
                    (scalar::NUMBER, None)
                        if matches!(
                            self.known_name(former.global()),
                            Some(Known::FixedInteger { .. })
                        ) =>
                    {
                        let [sign, width] = arguments[..] else {
                            return Ok(None);
                        };
                        self.rep_word(member, RepWord::Integer, &[sign, width, value], result)
                    }
                    (scalar::BYTE, Some(Table::Byte)) => {
                        // The type is `List(Byte)`, the list of the byte.
                        let Some((list, items)) = self.former_of(result)? else {
                            return Ok(None);
                        };
                        let [byte] = items[..] else {
                            return Ok(None);
                        };
                        let Value::Rigid(list_rigid) = self.state.region.rigid(list) else {
                            return Err(Wrong::Malformed);
                        };
                        let parameters = self.state.run_of(&[byte]);
                        let nil = self
                            .state
                            .constructed(&self.run, list_rigid, 0, parameters)?;
                        let fields = self.state.run_of(&[byte, value, nil]);
                        Ok(Some(
                            self.state.constructed(&self.run, list_rigid, 1, fields)?,
                        ))
                    }
                    (scalar::ADDRESS, Some(Table::Address)) => {
                        let [pointed] = arguments[..] else {
                            return Ok(None);
                        };
                        self.rep_word(member, RepWord::Address, &[pointed, value], result)
                    }
                    _ => Ok(None),
                }
            }
            (shape::ARRAY, _) => {
                let [element, _] = arguments[..] else {
                    return Ok(None);
                };
                self.rep_word(member, RepWord::Cells, &[element, value], result)
            }
            (shape::RECORD, [chain, ..]) => {
                let fields = match self.record(type_)? {
                    Some(_) => Fields::Projected(value),
                    // The one constructor built of several.
                    None => match self.constructed_fields(former, value)? {
                        Some((given, _)) => given,
                        None => return Ok(None),
                    },
                };
                self.record_rep(rep, type_, fields, *chain, result)
            }
            (shape::TAGGED | shape::UNTAGGED | shape::NICHE, [chain, ..]) => {
                let Some((fields, constructor)) = self.constructed_fields(former, value)? else {
                    return Ok(None);
                };
                self.choice_rep(rep, type_, fields, constructor, *chain, result)
            }
            _ => Ok(None),
        }
    }

    /// The fields of a value that is a constructor of `former`, with its
    /// number; none where it is no constructor.
    fn constructed_fields(
        &mut self,
        former: RigidNode,
        value: Value<R::Unknown>,
    ) -> Result<ConstructedFields<R::Unknown>, Wrong> {
        let value = self.weak_head(value)?;
        let Some((node, number)) = self.state.constructor_of(&self.run, value)? else {
            return Ok(None);
        };
        let parameters = self.state.parameters(&self.run, former.global())?;
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        Ok(Some((
            Fields::Given {
                constructor: node.mention,
                arguments,
                parameters,
            },
            number,
        )))
    }

    /// `rep` of a value of a type of several constructors, the value the
    /// constructor `constructor`: down the chain of choices to its record.
    fn choice_rep(
        &mut self,
        rep: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        fields: Fields<R::Unknown>,
        constructor: u32,
        chain: Value<R::Unknown>,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        // The `.Error`s around the record, from the outside in.
        let mut around = Vec::new();
        let mut chain = chain;
        let mut result = result;
        let mut at = 0;
        let record = loop {
            self.state.step()?;
            let Some((number, links)) = self.link(chain)? else {
                return Ok(None);
            };
            match (number, &links[..]) {
                (shape::LAST, [record]) if at == constructor => break *record,
                (shape::CHOICE, [record, rest]) => {
                    let Some((sides, sided)) = self.former_of(result)? else {
                        return Ok(None);
                    };
                    let [this, other] = sided[..] else {
                        return Ok(None);
                    };
                    if at == constructor {
                        let Some(inner) = self.chosen_record(rep, type_, fields, *record, this)?
                        else {
                            return Ok(None);
                        };
                        let value = self.side(sides, 0, [this, other], inner)?;
                        return self.wrapped(around, value);
                    }
                    around.push((sides, [this, other]));
                    chain = *rest;
                    result = other;
                    at += 1;
                }
                _ => return Ok(None),
            }
        };
        let Some(inner) = self.chosen_record(rep, type_, fields, record, result)? else {
            return Ok(None);
        };
        self.wrapped(around, inner)
    }

    /// A value put inside the `.Error`s of the choices before it.
    fn wrapped(
        &mut self,
        around: Vec<(RigidNode, [Value<R::Unknown>; 2])>,
        inner: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let mut value = inner;
        for (sides, types) in around.into_iter().rev() {
            value = self.side(sides, 1, types, value)?;
        }
        Ok(Some(value))
    }

    /// `.Ok` or `.Error` of `Result(this, other)` at a value.
    fn side(
        &mut self,
        sides: RigidNode,
        number: usize,
        types: [Value<R::Unknown>; 2],
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let Value::Rigid(sides) = self.state.region.rigid(sides) else {
            return Err(Wrong::Malformed);
        };
        let arguments = self.state.run_of(&[types[0], types[1], value]);
        self.state.constructed(&self.run, sides, number, arguments)
    }

    /// The record of the constructor a value is, laid out as `record`
    /// (a `.Record`).
    fn chosen_record(
        &mut self,
        rep: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        fields: Fields<R::Unknown>,
        record: Value<R::Unknown>,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Some((shape::RECORD, links)) = self.link(record)? else {
            return Ok(None);
        };
        let Some(chain) = links.first().copied() else {
            return Ok(None);
        };
        self.record_rep(rep, type_, fields, chain, result)
    }

    /// `rep` of a record: the tuple of `rep` of each field with bytes,
    /// along the links of its layout, read in a loop.
    fn record_rep(
        &mut self,
        rep: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        fields: Fields<R::Unknown>,
        chain: Value<R::Unknown>,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        // The types of the fields: of the record, or of the constructor.
        let mut telescope = match fields {
            Fields::Projected(_) => match self.record(type_)? {
                Some(record) => record.telescope,
                None => return Ok(None),
            },
            Fields::Given { constructor, .. } => {
                let Some((former, _)) = self.former_of(type_)? else {
                    return Ok(None);
                };
                // The parameters of the type given.
                self.fields_of(former, constructor)?.0
            }
        };
        let mut heads = Vec::new();
        let mut chain = chain;
        let mut result = result;
        let mut position = 0u32;
        let unit = loop {
            self.state.step()?;
            let Some((number, links)) = self.link(chain)? else {
                return Ok(None);
            };
            match (number, &links[..]) {
                (shape::END, []) => {
                    let Some((unit, _)) = self.former_of(result)? else {
                        return Ok(None);
                    };
                    let Value::Rigid(unit) = self.state.region.rigid(unit) else {
                        return Err(Wrong::Malformed);
                    };
                    break self
                        .state
                        .constructed(&self.run, unit, 0, Arguments::NONE)?;
                }
                (shape::ERASED, [rest]) => {
                    let Some(field) = self.field_at(fields, position)? else {
                        return Ok(None);
                    };
                    if let Some(telescope) = &mut telescope {
                        self.give(telescope, field)?;
                    }
                    position += 1;
                    chain = *rest;
                }
                (shape::FIELD, [_, _, rest]) => {
                    let Some(field) = self.field_at(fields, position)? else {
                        return Ok(None);
                    };
                    let Some(telescope) = &mut telescope else {
                        return Err(Wrong::Malformed);
                    };
                    let field_type = self.parameter(telescope)?;
                    self.give(telescope, field)?;
                    let arguments = self.state.run_of(&[field_type, field]);
                    let head = self.state.eliminate_value(
                        &self.run,
                        rep,
                        Elimination::Apply(arguments),
                    )?;
                    heads.push(head);
                    // `(head: Rep(layout), tail: Rep(rest))`.
                    let Value::TupleType(closure) = self.weak_head(result)? else {
                        return Ok(None);
                    };
                    let mut pair = self.telescope_of(closure)?;
                    self.give(&mut pair, head)?;
                    result = self.parameter(&pair)?;
                    position += 1;
                    chain = *rest;
                }
                _ => return Ok(None),
            }
        };
        let mut value = unit;
        for head in heads.into_iter().rev() {
            let pair = self.state.run_of(&[head, value]);
            value = self.state.region.tuple(pair);
        }
        Ok(Some(value))
    }

    /// The field at `position` of a record.
    fn field_at(
        &mut self,
        fields: Fields<R::Unknown>,
        position: u32,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        match fields {
            Fields::Projected(value) => Ok(Some(self.state.eliminate_value(
                &self.run,
                value,
                Elimination::Project(position),
            )?)),
            Fields::Given {
                arguments,
                parameters,
                ..
            } => Ok(self
                .state
                .region
                .value(arguments.start + parameters + position)),
        }
    }

    /// A word of `rep` at its arguments, where the block states it read
    /// one and its type is the one `rep` states.
    fn rep_word(
        &mut self,
        member: RigidNode,
        word: RepWord,
        arguments: &[Value<R::Unknown>],
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let global = member.global();
        let Some(of) = self.state.block_of(global) else {
            return Ok(None);
        };
        let Some(mention) = self.run.rep_word(of, global.member, word) else {
            return Ok(None);
        };
        let read = self.evaluate(mention, crate::rules::value::Environment::EMPTY)?;
        // A definition, which waits as its head until it is opened.
        let read_global = match read {
            Value::Neutral(neutral) => match self.state.region.neutrals[neutral.0] {
                NeutralNode {
                    head: Head::Definition(definition),
                    elimination: None,
                    ..
                } => definition.global(),
                _ => return Err(Wrong::NoRule),
            },
            _ => return Err(Wrong::NoRule),
        };
        match self.known_name(read_global) {
            Some(Known::RepWord { word: stated, rep }) if stated == word => {
                let named = self.companion(read_global, rep)?;
                if !self.state.same_global(named, global) {
                    return Err(Wrong::NoRule);
                }
            }
            _ => return Err(Wrong::NoRule),
        }
        // Its type at these arguments is the type `rep` states, by shape.
        let declared = self.state.type_by_rule(&self.run, read_global)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() as usize != arguments.len() {
            return Ok(None);
        }
        for argument in arguments {
            self.give(&mut telescope, *argument)?;
        }
        let gives = self.result(&telescope)?;
        // The shape, not the levels: the word is read at the levels of
        // the mention the block states, whatever `rep` is called at.
        if !self.levels_aside(|check| check.converts_as_it_stands(gives, result))? {
            return Ok(None);
        }
        let run = self.state.run_of(arguments);
        Ok(Some(self.state.eliminate_value(
            &self.run,
            read,
            Elimination::Apply(run),
        )?))
    }
}
