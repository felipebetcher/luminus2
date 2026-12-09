//! A value the checker computed, written as the nodes of its value form
//! (`walk.rs`): an array as its items, a tuple and a constructor as their
//! fields, a member alone that is a data symbol as its address, a field of
//! what a declared function gives as that field of the call. A function
//! value is the code of a copy or of a declared function, and an address
//! in static data the call of the declared function that gives it.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! Time: each part of the value once, beside what evaluation and the
//! copies it demands cost. Space: one entry of the stack for each part
//! waiting.

use super::Crossed;
use super::fields::{arguments_of, field_types};
use super::writing::{Work, Writing};
use crate::value::{ListItems, LiteralNode};
use luminus_copies::{Callee, Node};
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::known::InHand;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::CompiledForRules;
use luminus_structures::Id;
use luminus_terms::Declaration;
use luminus_values::value::ValueForm;

use crate::admission::check::Check;
use crate::value::{Mention, RigidNode, Value};
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_conversion::class::Held;
use luminus_rules_use_count::log::Given;

impl<'s> Check<'s> {
    /// Writes a value the checker computed at `node`, as the nodes of its
    /// value form. A function value is the code of a copy, demanded as a
    /// definition named as a value is, or of a declared function; a
    /// function written in a body that the value carries is a copy of its
    /// own (`function_written`). An address in static data is the call of
    /// the declared function that gives it, at its keys, as the program
    /// would write it (`language/memory.md`, The address of a constant).
    /// A part of no other form stays unwritten. One loop over a stack of
    /// the parts waiting.
    pub(super) fn write_value(
        &mut self,
        (layout, writing, work, crossed): (
            Option<RigidNode>,
            &mut Writing,
            &mut Work,
            &mut Vec<Crossed>,
        ),
        (value, type_): (Value, Option<Value>),
        node: Id<Node>,
    ) -> Result<(), Refusal> {
        let mut waiting = vec![(value, type_, node)];
        while let Some((value, type_, node)) = waiting.pop() {
            self.state_mut().step()?;
            let form = self
                .converting()
                .weak_head(value)?
                .as_it_stands_or_fault()?;
            if (form.function().is_some() || form.rigid().is_some())
                && let Some(code) = self.code_of((layout, writing, work, crossed), value)?
            {
                writing.copies.write(node, Node::Code(code));
                continue;
            }
            let mut parts = |writing: &mut Writing, values: &[Value], types: Vec<Option<Value>>| {
                let nodes: Vec<Id<Node>> =
                    values.iter().map(|_| writing.copies.reserve()).collect();
                for ((&value, type_), &node) in values.iter().zip(types).zip(&nodes) {
                    waiting.push((value, type_, node));
                }
                writing.copies.list(&nodes)
            };
            let written = match form {
                ValueForm::Literal(literal) => match self.machine.region()[literal] {
                    LiteralNode::Natural { magnitude, .. } => {
                        let words = self.machine.region().words(magnitude).to_vec();
                        let magnitude = writing.copies.magnitude(&words);
                        Node::Number {
                            negative: false,
                            magnitude,
                        }
                    }
                    LiteralNode::Word {
                        negative,
                        magnitude,
                        ..
                    } => {
                        let words = self.machine.region().words(magnitude).to_vec();
                        let magnitude = writing.copies.magnitude(&words);
                        Node::Number {
                            negative,
                            magnitude,
                        }
                    }
                    LiteralNode::List {
                        items: ListItems::Each(items),
                        ..
                    } => {
                        let values = arguments_of(&*self, items);
                        let types = vec![None; values.len()];
                        Node::Items(parts(writing, &values, types))
                    }
                    LiteralNode::List {
                        items: ListItems::Repeated { item, count },
                        ..
                    } => {
                        let words = self.machine.region().words(count).to_vec();
                        let count = writing.copies.magnitude(&words);
                        let reserved = writing.copies.reserve();
                        waiting.push((item, None, reserved));
                        Node::Repeated {
                            item: reserved,
                            count,
                        }
                    }
                    LiteralNode::Offset { .. } => continue,
                },
                ValueForm::Tuple(tuple) => {
                    let values = arguments_of(&*self, self.machine.region()[tuple].fields());
                    let types = field_types(&mut self.typing(), type_, None, &values)?;
                    Node::Tuple(parts(writing, &values, types))
                }
                ValueForm::Constructed(_) => {
                    let constructed = Value::from(form);
                    // Where code runs a list is an array in hand, and a
                    // content the value it holds.
                    match self.converting().in_hand(constructed)? {
                        Some(InHand::Items(items)) => {
                            let types = vec![None; items.len()];
                            let items = parts(writing, &items, types);
                            writing.copies.write(node, Node::Items(items));
                            continue;
                        }
                        Some(InHand::Held(held)) => {
                            waiting.push((held, None, node));
                            continue;
                        }
                        None => {}
                    }
                    let Some((number, fields)) = self.machine.taken(&self.writer, constructed)?
                    else {
                        continue;
                    };
                    let values = arguments_of(&*self, fields);
                    let types = field_types(&mut self.typing(), type_, Some(number), &values)?;
                    Node::Constructed {
                        constructor: number.raw(),
                        fields: parts(writing, &values, types),
                    }
                }
                ValueForm::Function(_) => {
                    let id = self.function_written(writing, (value, type_), work)?;
                    if let Some(type_) = type_ {
                        self.copy_as_value((layout, writing), id, (type_, &[]))?;
                    }
                    Node::Code(Callee::Copy(id))
                }
                ValueForm::Rigid(rigid) => {
                    let rigid = self.machine.region()[rigid];
                    let Some(arguments) = rigid.arguments() else {
                        // A member alone: the address of a data symbol.
                        let Some((data, first)) = self.data_symbol(layout, writing, value)? else {
                            continue;
                        };
                        waiting.extend(first.map(|(value, node)| (value, None, node)));
                        writing.copies.write(node, Node::Data(data));
                        continue;
                    };
                    let arguments = arguments_of(&*self, arguments);
                    let Some((callee, nodes)) = self.static_address(
                        (layout, writing, crossed),
                        rigid.mention(),
                        &arguments,
                    )?
                    else {
                        continue;
                    };
                    let mut written = Vec::with_capacity(nodes.len());
                    for (argument, runs) in arguments.into_iter().zip(nodes) {
                        written.push(if runs {
                            let reserved = writing.copies.reserve();
                            waiting.push((argument, None, reserved));
                            reserved
                        } else {
                            writing.copies.node(Node::Erased)
                        });
                    }
                    let arguments = writing.copies.list(&written);
                    Node::Call { callee, arguments }
                }
                // A field of what a declared function gives, as of the
                // float a literal is: the field of the call.
                ValueForm::Neutral(neutral) => {
                    let neutral = self.machine.region()[neutral];
                    let (Some(field), Some(eliminated)) = (
                        neutral.elimination().and_then(|step| step.projection()),
                        neutral.eliminated(),
                    ) else {
                        continue;
                    };
                    let value = writing.copies.reserve();
                    waiting.push((eliminated, None, value));
                    Node::Field { value, field }
                }
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::TupleType(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_) => continue,
            };
            writing.copies.write(node, written);
        }
        Ok(())
    }

    /// The code a function value the checker computed is, where it names
    /// a definition: its copy, demanded as a definition named as a value
    /// is, or the declared function at its prototype.
    fn code_of(
        &mut self,
        (layout, writing, work, crossed): (
            Option<RigidNode>,
            &mut Writing,
            &mut Work,
            &mut Vec<Crossed>,
        ),
        value: Value,
    ) -> Result<Option<Callee>, Refusal> {
        let Some(copy) = self.counting().demanded(value, &[], true)? else {
            return Ok(None);
        };
        let global = copy.mention.global();
        match self.machine.declaration(&self.writer, global) {
            Some(Declaration::Definition { .. }) => {
                let (mention, values) = (copy.mention, copy.values.clone());
                let id = self.copy_written(writing, copy, work)?;
                let type_ = self.machine.declared_type(&self.writer, mention)?;
                self.copy_as_value((layout, writing), id, (type_, &values))?;
                Ok(Some(Callee::Copy(id)))
            }
            Some(Declaration::External { variadic, .. }) => {
                let (_, crossing) =
                    self.crossed_at(layout, copy.mention, &copy.values, variadic, crossed)?;
                let values = (copy.mention, &copy.values[..]);
                Ok(Some(self.declared_callee(
                    (layout, writing),
                    values,
                    crossing,
                )?))
            }
            _ => Ok(None),
        }
    }

    /// A declared function applied in a value the checker computed, an
    /// address in static data: the declared function at its prototype,
    /// and for each argument whether it is in the program, by the class
    /// of its binder. None for a member that is not declared so.
    fn static_address(
        &mut self,
        (layout, writing, crossed): (Option<RigidNode>, &mut Writing, &mut Vec<Crossed>),
        mention: Mention,
        arguments: &[Value],
    ) -> Result<Option<(Callee, Vec<bool>)>, Refusal> {
        let global = mention.global();
        let Some((_, _, variadic, _, _, _)) = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
        else {
            return Ok(None);
        };
        let type_ = self.machine.declared_type(&self.writer, mention)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let kind = telescope.kind();
        let mut runs = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            // A key of a declared function is in the call, as at a call
            // in the program (`copy_call`).
            runs.push(
                match self.converting().computed_argument(kind, &binder, type_)? {
                    ComputedArgument::Closed => true,
                    ComputedArgument::UpToVariables => false,
                    ComputedArgument::Held => self
                        .counting()
                        .held_where_given(Held::Linear, type_, binder.mark, Given::binder())?
                        .is_some(),
                },
            );
            self.converting().give(&mut telescope, argument)?;
        }
        let given: Vec<_> = arguments.iter().copied().map(Some).collect();
        let (_, crossing) = self.crossed_at(layout, mention, &given, variadic, crossed)?;
        let callee = self.declared_callee((layout, writing), (mention, &given), crossing)?;
        Ok(Some((callee, runs)))
    }
}
