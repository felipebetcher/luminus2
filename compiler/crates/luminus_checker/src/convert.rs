//! Conversion (`language/theory.md`, Conversion and equality): whether two
//! values are one, and whether a type fits where another is asked.
//!
//! Both values are read at their weak heads and compared by their heads,
//! then part by part; a function is compared with any value by eta. What
//! the comparison needs of levels it answers, as facts `lower <= upper`,
//! and the rule that asked tells them: a comparison tells nothing.
//!
//! Time: O(the parts compared), with the computation each weak head costs.

use crate::evaluate::{Reader, Work};
use crate::values::{Closure, Elimination, Head, Level, Node, Spine, Value};
use crate::world::Wrong;

/// A fact about levels a comparison needs: `lower` at most `upper`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtMost {
    pub lower: Level,
    pub upper: Level,
}

/// How two values are compared.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparison {
    /// One value.
    Same,
    /// The left fits where the right is asked: a sort at a level as low
    /// or lower, a function type by its result.
    Fits,
}

/// A comparison in work: what it reads, and the facts it needs.
pub struct Converting<'w, 'b> {
    pub reader: Reader<'w, 'b>,
    pub needs: Vec<AtMost>,
}

impl Converting<'_, '_> {
    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks.
    pub fn compare(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
        }
        work.nested(|work| self.heads(work, depth, left, right, comparison))
    }

    /// `compare`, one level down: the two values at their weak heads.
    fn heads(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        let left = self.reader.weak_head(work, left)?;
        let right = self.reader.weak_head(work, right)?;
        if left == right {
            return Ok(true);
        }
        let store = self.reader.store();
        match (store.node(left), store.node(right)) {
            (
                Node::Sort {
                    class: left_class,
                    level: left_level,
                },
                Node::Sort {
                    class: right_class,
                    level: right_level,
                },
            ) => {
                // A type belongs to a marked sort by its class, which the
                // rule that places it asks (`language/theory.md`, The
                // class): where a type is asked, a sort fits by its level.
                if comparison == Comparison::Same && left_class != right_class {
                    return Ok(false);
                }
                self.needs.push(AtMost {
                    lower: left_level,
                    upper: right_level,
                });
                if comparison == Comparison::Same {
                    self.needs.push(AtMost {
                        lower: right_level,
                        upper: left_level,
                    });
                }
                Ok(true)
            }
            (
                Node::FunctionType {
                    kind: left_kind,
                    closure: left_closure,
                },
                Node::FunctionType {
                    kind: right_kind,
                    closure: right_closure,
                },
            ) => {
                if left_kind != right_kind {
                    return Ok(false);
                }
                let Some(variables) =
                    self.binders_same(work, depth, left_closure, right_closure)?
                else {
                    return Ok(false);
                };
                let left_result = self.reader.result(work, left_closure, &variables)?;
                let right_result = self.reader.result(work, right_closure, &variables)?;
                self.compare(
                    work,
                    depth + variables.len() as u32,
                    left_result,
                    right_result,
                    comparison,
                )
            }
            (Node::TupleType(left_closure), Node::TupleType(right_closure)) => Ok(self
                .binders_same(work, depth, left_closure, right_closure)?
                .is_some()),
            (Node::Function { closure, .. }, _) => {
                self.eta(work, depth, closure, left, right, false)
            }
            (_, Node::Function { closure, .. }) => {
                self.eta(work, depth, closure, right, left, true)
            }
            (Node::Tuple(left_fields), Node::Tuple(right_fields)) => {
                let left_fields = store.list(left_fields).to_vec();
                let right_fields = store.list(right_fields).to_vec();
                self.all_same(work, depth, &left_fields, &right_fields)
            }
            (Node::Tuple(fields), Node::Waits { .. }) => {
                self.tuple_eta(work, depth, store.list(fields).to_vec(), right)
            }
            (Node::Waits { .. }, Node::Tuple(fields)) => {
                self.tuple_eta(work, depth, store.list(fields).to_vec(), left)
            }
            (
                Node::Rigid {
                    global: left_global,
                    arguments: left_arguments,
                    ..
                },
                Node::Rigid {
                    global: right_global,
                    arguments: right_arguments,
                    ..
                },
            ) => {
                if left_global != right_global {
                    return Ok(false);
                }
                let left_arguments = store.list(left_arguments).to_vec();
                let right_arguments = store.list(right_arguments).to_vec();
                self.all_same(work, depth, &left_arguments, &right_arguments)
            }
            (
                Node::Waits {
                    head: left_head,
                    spine: left_spine,
                },
                Node::Waits {
                    head: right_head,
                    spine: right_spine,
                },
            ) => {
                // Two mentions of one member are one where their levels
                // are (`language/theory.md`, Universes), which the levels
                // read: the heads are compared by what they name.
                let same_head = match (left_head, right_head) {
                    (Head::Global(left, _), Head::Global(right, _)) => left == right,
                    (left, right) => left == right,
                };
                if !same_head {
                    return Ok(false);
                }
                self.spines_same(work, depth, left_spine, right_spine)
            }
            _ => Ok(false),
        }
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it: the variables, where
    /// every binder is one.
    fn binders_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Closure,
        right: Closure,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let count = self.reader.binders(left);
        if count != self.reader.binders(right) {
            return Ok(None);
        }
        let mut variables = Vec::with_capacity(count);
        for index in 0..count {
            let left_type = self.reader.binder_type(work, left, &variables)?;
            let right_type = self.reader.binder_type(work, right, &variables)?;
            if !self.compare(
                work,
                depth + index as u32,
                left_type,
                right_type,
                Comparison::Same,
            )? {
                return Ok(None);
            }
            variables.push(self.reader.store().variable(depth + index as u32));
        }
        Ok(Some(variables))
    }

    /// A function compared with a value by eta: both applied to new
    /// variables.
    fn eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        closure: Closure,
        function: Value,
        other: Value,
        swapped: bool,
    ) -> Result<bool, Wrong> {
        let count = self.reader.binders(closure) as u32;
        let variables: Vec<Value> = (0..count)
            .map(|index| self.reader.store().variable(depth + index))
            .collect();
        let applied = self.reader.apply(work, function, &variables)?;
        let other = self.reader.apply(work, other, &variables)?;
        let (left, right) = if swapped {
            (other, applied)
        } else {
            (applied, other)
        };
        self.compare(work, depth + count, left, right, Comparison::Same)
    }

    fn tuple_eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        fields: Vec<Value>,
        other: Value,
    ) -> Result<bool, Wrong> {
        for (index, field) in fields.into_iter().enumerate() {
            let projected = self.reader.project(work, other, index as u32)?;
            if !self.compare(work, depth, field, projected, Comparison::Same)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn all_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: &[Value],
        right: &[Value],
    ) -> Result<bool, Wrong> {
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            if !self.compare(work, depth, *left, *right, Comparison::Same)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn spines_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Spine,
        right: Spine,
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        let left = store.eliminations(left);
        let right = store.eliminations(right);
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.into_iter().zip(right) {
            let same = match (left, right) {
                (Elimination::Apply(left), Elimination::Apply(right)) => {
                    let left = store.list(left).to_vec();
                    let right = store.list(right).to_vec();
                    self.all_same(work, depth, &left, &right)?
                }
                (Elimination::Project(left), Elimination::Project(right)) => left == right,
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
