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
//!   (`Check::stated_mention`), since the two of `bytes.lus` are of a module the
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
//!   record, the last one's record alone;
//! - a value of `Unaligned(T)` is `rep` of its `unpack` at `T`, the bytes
//!   it has at its type, with `unpack` the member the block in work states
//!   it read (`Stating::Packing`).
//!
//! It is stuck where the layout is, at a float, at code,
//! where the value of a type of several constructors is no constructor,
//! and where the block states no word it needs.
//!
//! Time: O(the links of the layout read), each field a call of `rep`
//! that waits until it is opened. Space: a value for each link.

use crate::enumerations::{ListForm, ResultSide};
use luminus_terms::{ConstructorNumber, Known, RepWord, Stating, Table};
use luminus_work::for_rules::WorkForRules;

use crate::layer::Aside;
use crate::layer::Converting;
use crate::layout_node::{LayoutNode, ScalarKind};
use crate::value::{Arguments, Elimination, Mention, RigidNode, Value};
use luminus_work::run::Wrong;

/// A former with the values it is given.
type Applied = Option<(RigidNode, Vec<Value>)>;

/// The fields of a constructor a value is, with its number.
type ConstructedFields = Option<(Fields, ConstructorNumber)>;

/// Where the fields of a record are read from.
#[derive(Clone, Copy)]
enum Fields {
    /// By projection of the value.
    Projected(Value),
    /// The arguments of a constructor after its parameters: its fields.
    Given {
        constructor: Mention,
        fields: Arguments,
    },
}

impl<'s> Converting<'s> {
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
    ) -> Result<Option<Value>, Wrong> {
        let mut given = Vec::with_capacity(2);
        for run in runs {
            for position in 0..run.count() {
                given.push(
                    self.state()
                        .region()
                        .argument(*run, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
        }
        let [type_, value] = given[..] else {
            return Ok(None);
        };
        let rep = self
            .state_mut()
            .values()
            .rigid(RigidNode::new(member.mention(), None));
        let Some(laid) = self.layout_of(member, type_)? else {
            return Ok(None);
        };
        let result = self.rep_type(member, type_, value)?;
        self.rep_of(member, rep, type_, value, laid, result)
    }

    /// `layout(T)` at its weak head, by the member stated beside `rep`.
    fn layout_of(&mut self, rep: RigidNode, type_: Value) -> Result<Option<Value>, Wrong> {
        let Some(Known::Rep { layout }) = self.known_name(rep.global()) else {
            return Ok(None);
        };
        let layout = self.companion(rep.global(), layout)?;
        let layout = Value::Rigid(self.state_mut().bare(layout)?);
        let arguments = self.state_mut().run_of(&[type_]);
        let call = self.evaluating(|machine, work| {
            machine.eliminate_value(work, layout, Elimination::Apply(arguments))
        })?;
        self.weak_head(call).map(Some)
    }

    /// The type `rep` states at a type and a value: `Rep(layout(T))`.
    fn rep_type(&mut self, rep: RigidNode, type_: Value, value: Value) -> Result<Value, Wrong> {
        let declared =
            self.evaluating(|machine, work| machine.declared_type(work, rep.mention()))?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Err(Wrong::malformed());
        };
        let mut telescope = self.telescope_of(closure)?;
        self.give(&mut telescope, type_)?;
        self.give(&mut telescope, value)?;
        self.result(&telescope)
    }

    /// The former and the arguments of a type at its weak head.
    fn former_of(&mut self, type_: Value) -> Result<Applied, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state().region()[rigid];
        let given = node.arguments().unwrap_or(Arguments::NONE);
        let mut arguments = Vec::with_capacity(given.count() as usize);
        for position in 0..given.count() {
            arguments.push(
                self.state()
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((node, arguments)))
    }

    /// `rep` of a value of a type whose layout is `laid`, of the type
    /// `result`.
    fn rep_of(
        &mut self,
        member: RigidNode,
        rep: Value,
        type_: Value,
        value: Value,
        laid: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some(node) = self.layout_node(laid)? else {
            return Ok(None);
        };
        let Some((former, arguments)) = self.former_of(type_)? else {
            // A tuple type is a record.
            return match node {
                LayoutNode::Record { fields, .. } => {
                    self.record_rep(rep, type_, Fields::Projected(value), fields, result)
                }
                LayoutNode::Scalar { .. }
                | LayoutNode::Array { .. }
                | LayoutNode::Unaligned { .. }
                | LayoutNode::Field { .. }
                | LayoutNode::Erased { .. }
                | LayoutNode::End { .. }
                | LayoutNode::Tagged { .. }
                | LayoutNode::Untagged { .. }
                | LayoutNode::Choice { .. }
                | LayoutNode::Last { .. }
                | LayoutNode::Niche { .. } => Ok(None),
            };
        };
        match node {
            LayoutNode::Scalar { kind, .. } => {
                let Some(kind) = self.scalar_kind(kind)? else {
                    return Ok(None);
                };
                let table = match self.known_name(former.global()) {
                    Some(Known::Former { table, .. }) => table,
                    _ => None,
                };
                match (kind, table) {
                    (ScalarKind::Number { .. }, None)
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
                    (ScalarKind::Byte {}, Some(Table::Byte)) => {
                        // The type is `List(Byte)`, the list of the byte.
                        let Some((list, items)) = self.former_of(result)? else {
                            return Ok(None);
                        };
                        let [byte] = items[..] else {
                            return Ok(None);
                        };
                        let Value::Rigid(list_rigid) = self.state_mut().values().rigid(list) else {
                            return Err(Wrong::malformed());
                        };
                        let parameters = self.state_mut().run_of(&[byte]);
                        let nil = self.evaluating(|machine, work| {
                            machine.constructed(
                                work,
                                list_rigid,
                                ListForm::Nil.number(),
                                parameters,
                            )
                        })?;
                        let fields = self.state_mut().run_of(&[byte, value, nil]);
                        Ok(Some(self.evaluating(|machine, work| {
                            machine.constructed(
                                work,
                                list_rigid,
                                ListForm::Prepend.number(),
                                fields,
                            )
                        })?))
                    }
                    (ScalarKind::Address {}, Some(Table::Address)) => {
                        let [pointed] = arguments[..] else {
                            return Ok(None);
                        };
                        self.rep_word(member, RepWord::Address, &[pointed, value], result)
                    }
                    _ => Ok(None),
                }
            }
            LayoutNode::Array { .. } => {
                let [element, _] = arguments[..] else {
                    return Ok(None);
                };
                self.rep_word(member, RepWord::Cells, &[element, value], result)
            }
            LayoutNode::Record { fields: chain, .. } => {
                let fields = match self.record(type_)? {
                    Some(_) => Fields::Projected(value),
                    // The one constructor built of several.
                    None => match self.constructed_fields(former, value)? {
                        Some((given, _)) => given,
                        None => return Ok(None),
                    },
                };
                self.record_rep(rep, type_, fields, chain, result)
            }
            // The bytes of a value at alignment 1 are those it has at its
            // type: `rep` of what `unpack` gives.
            LayoutNode::Unaligned { .. } => {
                let [inner] = arguments[..] else {
                    return Ok(None);
                };
                let Some(unpacked) = self.packing(former, false, inner, value)? else {
                    return Ok(None);
                };
                let arguments = self.state_mut().run_of(&[inner, unpacked]);
                Ok(Some(self.evaluating(|machine, work| {
                    machine.eliminate_value(work, rep, Elimination::Apply(arguments))
                })?))
            }
            LayoutNode::Tagged { constructors, .. }
            | LayoutNode::Untagged { constructors, .. }
            | LayoutNode::Niche { constructors, .. } => {
                let Some((fields, constructor)) = self.constructed_fields(former, value)? else {
                    return Ok(None);
                };
                let count = self
                    .state()
                    .constructor_mentions(self.work(), former.mention())
                    .len();
                let chosen = ConstructorNumber::each(count).map(|at| at == constructor);
                self.choice_rep(rep, type_, fields, chosen, constructors, result)
            }
            LayoutNode::Field { .. }
            | LayoutNode::Erased { .. }
            | LayoutNode::End { .. }
            | LayoutNode::Choice { .. }
            | LayoutNode::Last { .. } => Ok(None),
        }
    }

    /// The fields of a value that is a constructor of `former`, with its
    /// number; none where it is no constructor.
    fn constructed_fields(
        &mut self,
        former: RigidNode,
        value: Value,
    ) -> Result<ConstructedFields, Wrong> {
        let value = self.weak_head(value)?;
        let Some((node, number)) =
            self.evaluating(|machine, work| machine.constructor_of(work, value))?
        else {
            return Ok(None);
        };
        let parameters = self.state().parameters(self.work(), former.global())?;
        let arguments = node.arguments().unwrap_or(Arguments::NONE);
        Ok(Some((
            Fields::Given {
                constructor: node.mention(),
                // Where it holds fewer than the parameters, no field.
                fields: arguments.skipping(parameters).unwrap_or(Arguments::NONE),
            },
            number,
        )))
    }

    /// `rep` of a value of a type of several constructors: down the chain
    /// of choices, one for each constructor in order, to the record of
    /// the one `chosen` says the value is.
    fn choice_rep(
        &mut self,
        rep: Value,
        type_: Value,
        fields: Fields,
        mut chosen: impl Iterator<Item = bool>,
        chain: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        // The `.Error`s around the record, from the outside in.
        let mut around = Vec::new();
        let mut chain = chain;
        let mut result = result;
        let Some(mut this_one) = chosen.next() else {
            return Ok(None);
        };
        let record = loop {
            self.state_mut().step()?;
            match self.layout_node(chain)? {
                Some(LayoutNode::Last { record }) if this_one => break record,
                Some(LayoutNode::Choice { record, rest }) => {
                    let Some((sides, sided)) = self.former_of(result)? else {
                        return Ok(None);
                    };
                    let [this, other] = sided[..] else {
                        return Ok(None);
                    };
                    if this_one {
                        let Some(inner) = self.chosen_record(rep, type_, fields, record, this)?
                        else {
                            return Ok(None);
                        };
                        let value = self.side(sides, ResultSide::Ok, [this, other], inner)?;
                        return self.wrapped(around, value);
                    }
                    around.push((sides, [this, other]));
                    chain = rest;
                    result = other;
                    let Some(next) = chosen.next() else {
                        return Ok(None);
                    };
                    this_one = next;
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
        around: Vec<(RigidNode, [Value; 2])>,
        inner: Value,
    ) -> Result<Option<Value>, Wrong> {
        let mut value = inner;
        for (sides, types) in around.into_iter().rev() {
            value = self.side(sides, ResultSide::Error, types, value)?;
        }
        Ok(Some(value))
    }

    /// `.Ok` or `.Error` of `Result(this, other)` at a value.
    fn side(
        &mut self,
        sides: RigidNode,
        side: ResultSide,
        types: [Value; 2],
        value: Value,
    ) -> Result<Value, Wrong> {
        let Value::Rigid(sides) = self.state_mut().values().rigid(sides) else {
            return Err(Wrong::malformed());
        };
        let arguments = self.state_mut().run_of(&[types[0], types[1], value]);
        Ok(self.evaluating(|machine, work| {
            machine.constructed(work, sides, side.number(), arguments)
        })?)
    }

    /// The record of the constructor a value is, laid out as `record`
    /// (a `.Record`).
    fn chosen_record(
        &mut self,
        rep: Value,
        type_: Value,
        fields: Fields,
        record: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some(LayoutNode::Record { fields: chain, .. }) = self.layout_node(record)? else {
            return Ok(None);
        };
        self.record_rep(rep, type_, fields, chain, result)
    }

    /// `rep` of a record: the tuple of `rep` of each field with bytes,
    /// along the links of its layout, read in a loop.
    fn record_rep(
        &mut self,
        rep: Value,
        type_: Value,
        fields: Fields,
        chain: Value,
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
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
            self.state_mut().step()?;
            match self.layout_node(chain)? {
                Some(LayoutNode::End {}) => {
                    let Some((unit, _)) = self.former_of(result)? else {
                        return Ok(None);
                    };
                    let Value::Rigid(unit) = self.state_mut().values().rigid(unit) else {
                        return Err(Wrong::malformed());
                    };
                    break self.evaluating(|machine, work| {
                        machine.constructed(work, unit, ConstructorNumber::ONLY, Arguments::NONE)
                    })?;
                }
                Some(LayoutNode::Erased { rest }) => {
                    let Some(field) = self.field_at(fields, position)? else {
                        return Ok(None);
                    };
                    if let Some(telescope) = &mut telescope {
                        self.give(telescope, field)?;
                    }
                    position += 1;
                    chain = rest;
                }
                Some(LayoutNode::Field { rest, .. }) => {
                    let Some(field) = self.field_at(fields, position)? else {
                        return Ok(None);
                    };
                    let Some(telescope) = &mut telescope else {
                        return Err(Wrong::malformed());
                    };
                    let field_type = self.parameter(telescope)?;
                    self.give(telescope, field)?;
                    let arguments = self.state_mut().run_of(&[field_type, field]);
                    let head = self.evaluating(|machine, work| {
                        machine.eliminate_value(work, rep, Elimination::Apply(arguments))
                    })?;
                    heads.push(head);
                    // `(head: Rep(layout), tail: Rep(rest))`.
                    let Value::TupleType(closure) = self.weak_head(result)? else {
                        return Ok(None);
                    };
                    let mut pair = self.telescope_of(closure)?;
                    self.give(&mut pair, head)?;
                    result = self.parameter(&pair)?;
                    position += 1;
                    chain = rest;
                }
                _ => return Ok(None),
            }
        };
        let mut value = unit;
        for head in heads.into_iter().rev() {
            let pair = self.state_mut().run_of(&[head, value]);
            value = self.state_mut().values().tuple(pair);
        }
        Ok(Some(value))
    }

    /// The field at `position` of a record.
    fn field_at(&mut self, fields: Fields, position: u32) -> Result<Option<Value>, Wrong> {
        match fields {
            Fields::Projected(value) => Ok(Some(self.evaluating(|machine, work| {
                machine.eliminate_value(work, value, Elimination::Project(position))
            })?)),
            Fields::Given { fields, .. } => Ok(self.state().region().argument(fields, position)),
        }
    }

    /// A word of `rep` at its arguments, where the block states it read
    /// one and its type is the one `rep` states.
    fn rep_word(
        &mut self,
        member: RigidNode,
        word: RepWord,
        arguments: &[Value],
        result: Value,
    ) -> Result<Option<Value>, Wrong> {
        let global = member.global();
        let Some(of) = self.state().block_of(global) else {
            return Ok(None);
        };
        let Some((read_global, read)) =
            self.stated_mention(Stating::RepWord(word), Some((of, global.member())))?
        else {
            return Ok(None);
        };
        // Its type at these arguments is the type `rep` states, by shape.
        let declared = self.evaluating(|machine, work| machine.type_by_rule(work, read_global))?;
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
        let run = self.state_mut().run_of(arguments);
        Ok(Some(self.evaluating(|machine, work| {
            machine.eliminate_value(work, read, Elimination::Apply(run))
        })?))
    }
}
