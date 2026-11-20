//! Conversion (`language/theory.md`, Conversion and equality): whether two
//! values are one, and whether a type fits where another is asked.
//!
//! Two calls of one definition are first compared as written: they are
//! one where their arguments are and their two mentions are one
//! (`language/theory.md`, Universes; `universes.rs`). Otherwise both values
//! are read at their weak heads and compared by their heads, then part by
//! part; a function is compared with any value by eta.
//!
//! Conversion is a computation and asks no question. What a comparison
//! needs that only a question answers it answers as needs (`Need`), and
//! the rule that asked checks them (`features/conversion.rs`): the facts
//! `lower <= upper` that make two sorts one; two marks of one binder
//! that hold a value of its type alike (`language/theory.md`, The
//! class); and which row an equality of two function types or two tuple
//! types takes where their marks differ as written (`equality.rs`). A
//! comparison that fails needs nothing. A comparison that asks nothing
//! (`Converting::shapes`) holds every fact about levels, takes two marks
//! as one only where they are written alike, and leaves an equality
//! whose row turns on marks as written.
//!
//! Time: O(the parts compared), with the computation each weak head costs.

use crate::equality::Opened;
use crate::evaluate::{Reader, Work};
use crate::values::{Closure, Elimination, Head, Level, Node, Spine, Statement, Value};
use crate::world::{Context, Missing, Wrong};
use luminus_terms::{Class, Declaration, Form, Known, OneKind, Read as _, SequenceStatement};

/// A fact about levels a comparison needs: `lower` at most `upper`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtMost {
    pub lower: Level,
    pub upper: Level,
}

/// What a comparison needs to hold that a question answers: the rule
/// that asked for the comparison checks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Need {
    /// A fact about levels.
    Level(AtMost),
    /// That two marks, written on one binder, hold a value of `type_`,
    /// read in `context`, alike.
    Alike {
        type_: Value,
        context: Context,
        marks: (Option<Class>, Option<Class>),
    },
    /// That two function types or two tuple types, read in `context`,
    /// are apart by the marks of their binders, both classes known, as
    /// `apart` says: their equality is `Empty` where they are and the
    /// row of their parts where they are not.
    Apart {
        left: Value,
        right: Value,
        context: Context,
        apart: bool,
    },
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

/// A comparison in work: what it reads, what it needs, and the pairs of
/// equalities it is comparing by their rows.
pub struct Converting<'w, 'b> {
    pub reader: Reader<'w, 'b>,
    /// What the comparisons made need; none where the comparison asks
    /// nothing.
    needs: Option<Vec<Need>>,
    /// Whether every fact about levels holds, and two mentions of one
    /// member are one at any levels.
    levels_aside: bool,
    rows: Vec<(Value, Value)>,
}

impl<'w, 'b> Converting<'w, 'b> {
    /// A comparison that answers what it needs.
    pub fn new(reader: Reader<'w, 'b>) -> Self {
        Converting {
            reader,
            needs: Some(Vec::new()),
            levels_aside: false,
            rows: Vec::new(),
        }
    }

    /// A comparison of shapes, which asks nothing: every fact about
    /// levels holds, two mentions of one member are one at any levels,
    /// and two marks are one where they are written alike. For a
    /// computation, which cannot ask, and for what is at every level
    /// (`language/theory.md`, Universes).
    pub fn shapes(reader: Reader<'w, 'b>) -> Self {
        Converting {
            reader,
            needs: None,
            levels_aside: true,
            rows: Vec::new(),
        }
    }

    /// What the comparisons made need.
    pub fn needs(self) -> Vec<Need> {
        self.needs.unwrap_or_default()
    }

    /// Whether the comparison answers what it needs, its context read to
    /// `depth`: a need names a context its rule asks in.
    fn asks_at(&self, depth: u32) -> bool {
        self.needs.is_some() && self.reader.world.depth(self.reader.context) == depth
    }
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
        self.reader.depth = depth;
        let kept = self.kept();
        if work.nested(|work| self.written_same(work, depth, left, right))? {
            return Ok(true);
        }
        self.forget(kept);
        if work.nested(|work| self.heads(work, depth, left, right, comparison))? {
            return Ok(true);
        }
        self.forget(kept);
        if work.nested(|work| self.linear_same(work, depth, left, right))? {
            return Ok(true);
        }
        self.forget(kept);
        if work.nested(|work| self.equalities(work, depth, left, right))? {
            return Ok(true);
        }
        self.forget(kept);
        // Two proofs of one proposition.
        self.reader.depth = depth;
        if self.known_proof(work, left)? && self.known_proof(work, right)? {
            return Ok(true);
        }
        // Two values of a type of one value.
        if self.of_one_value(work, left, right)? {
            return Ok(true);
        }
        for side in [left, right] {
            if let Some(missing) = self.waits_on_missing(work, side)? {
                return Err(Wrong::Missing(missing));
            }
        }
        Ok(false)
    }

    /// Two values of which one at least is an `Equal`, by what each
    /// stands for (`equality.rs`): two equalities that did not compare as
    /// written by their rows, and an equality and any other value by its
    /// row. Two equalities met again inside their own rows are one: the
    /// rows are unfoldings, and no finite depth tells them apart. An
    /// equality whose row turns on marks is compared by each row it may
    /// take, and needs the marks to give the row that compared.
    fn equalities(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        let left = self.reader.weak_head(work, left)?;
        let right = self.reader.weak_head(work, right)?;
        let (one, other) = (
            self.reader.as_equality(left),
            self.reader.as_equality(right),
        );
        if one.is_none() && other.is_none() {
            return Ok(false);
        }
        if self.rows.contains(&(left, right)) {
            return Ok(true);
        }
        // What a side may stand for, each with what it needs: a side that
        // is no equality, or whose row does not open, as it is.
        let rows = |converting: &mut Self, work: &mut Work<'_>, side, equality| {
            let Some(equality) = equality else {
                return Ok(vec![(side, None)]);
            };
            let context = converting.reader.context;
            Ok(match converting.reader.opened(work, equality)? {
                Opened::Row(row) => vec![(row, None)],
                Opened::ByMarks { apart, alike } if converting.asks_at(depth) => {
                    let need = |apart| Need::Apart {
                        left: equality.left,
                        right: equality.right,
                        context,
                        apart,
                    };
                    vec![(apart, Some(need(true))), (alike, Some(need(false)))]
                }
                Opened::ByMarks { .. } | Opened::Stays => vec![(side, None)],
            })
        };
        let (left_rows, right_rows): (Vec<(Value, Option<Need>)>, Vec<_>) = (
            rows(self, work, left, one)?,
            rows(self, work, right, other)?,
        );
        if left_rows == [(left, None)] && right_rows == [(right, None)] {
            return Ok(false);
        }
        self.rows.push((left, right));
        let kept = self.kept();
        let mut same = Ok(false);
        'rows: for &(left_row, left_need) in &left_rows {
            for &(right_row, right_need) in &right_rows {
                same = self.compare(work, depth, left_row, right_row, Comparison::Same);
                if !matches!(same, Ok(false)) {
                    if let (Ok(true), Some(needs)) = (&same, &mut self.needs) {
                        needs.extend(left_need.into_iter().chain(right_need));
                    }
                    break 'rows;
                }
                self.forget(kept);
            }
        }
        self.rows.pop();
        same
    }

    /// Whether a value is known to be a proof; a value whose type is not
    /// found is not.
    fn known_proof(&self, work: &mut Work<'_>, value: Value) -> Result<bool, Wrong> {
        match self.reader.is_proof(work, value) {
            Err(Wrong::Bound) => Err(Wrong::Bound),
            Err(_) => Ok(false),
            answer => answer,
        }
    }

    /// Whether the type of one of two values, where it is known, has one
    /// value: then the two are one. A type not read is none.
    fn of_one_value(&self, work: &mut Work<'_>, left: Value, right: Value) -> Result<bool, Wrong> {
        let mut typed = |side| match self.reader.type_of(work, side) {
            Ok(Some(type_)) => self.reader.has_one_value(work, type_),
            Ok(None) => Ok(false),
            Err(wrong) => Err(wrong),
        };
        for side in [left, right] {
            match typed(side) {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(Wrong::Bound) => return Err(Wrong::Bound),
                Err(_) => {}
            }
        }
        Ok(false)
    }

    /// How many needs the comparisons so far made.
    fn kept(&self) -> usize {
        self.needs.as_ref().map_or(0, Vec::len)
    }

    /// Drops the needs a comparison that failed made past `kept`.
    fn forget(&mut self, kept: usize) {
        if let Some(needs) = &mut self.needs {
            needs.truncate(kept);
        }
    }

    /// Two calls of one definition, as written: one where their
    /// arguments are one and their two mentions are one. A comparison
    /// that does not show it, or stops, leaves them to be unfolded.
    fn written_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        let (
            Node::Waits {
                head: Head::Global(left_global, left_instance),
                spine: left_spine,
            },
            Node::Waits {
                head: Head::Global(right_global, right_instance),
                spine: right_spine,
            },
        ) = (store.node(left), store.node(right))
        else {
            return Ok(false);
        };
        if left_global != right_global
            || !self.mentions_one(
                left_global,
                (left_instance, left_spine),
                (right_instance, right_spine),
            )?
        {
            return Ok(false);
        }
        Ok(self
            .spines_same(work, depth, left_spine, right_spine)
            .unwrap_or(false))
    }

    /// Whether two mentions of a definition, under two instances and each
    /// with what eliminates it, are one: as two calls where both are
    /// called, binder levels aside.
    fn mentions_one(
        &self,
        global: crate::values::Global,
        (left, left_spine): (crate::values::Instance, Spine),
        (right, right_spine): (crate::values::Instance, Spine),
    ) -> Result<bool, Wrong> {
        if self.levels_aside || left == right {
            return Ok(true);
        }
        let store = self.reader.store();
        let called = |spine: Spine| {
            matches!(
                store.eliminations(spine).first(),
                Some(Elimination::Apply(_))
            )
        };
        let kind = if called(left_spine) && called(right_spine) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        self.reader.world.mentions_one(global, left, right, kind)
    }

    /// The feature a value at its weak head waits on, where another
    /// feature opens what it waits on: a layout of several constructors,
    /// and `rep` through one.
    pub(crate) fn waits_on_missing(
        &self,
        work: &mut Work<'_>,
        value: Value,
    ) -> Result<Option<Missing>, Wrong> {
        let value = self.reader.weak_head(work, value)?;
        let store = self.reader.store();
        let Node::Waits {
            head: Head::Global(global, instance),
            spine,
        } = store.node(value)
        else {
            return Ok(None);
        };
        match self.reader.known(global) {
            // A layout, and `rep` through it, stuck on what is not known
            // waits on nothing; one of several constructors waits on the
            // properties of types.
            Some(known @ (Known::Layout | Known::Rep { .. })) => {
                let Some(Elimination::Apply(arguments)) =
                    store.eliminations(spine).first().copied()
                else {
                    return Ok(None);
                };
                let (call, type_) = match (known, store.list(arguments)) {
                    (Known::Layout, &[type_]) => ((global, instance), type_),
                    (Known::Rep { layout }, &[type_, _]) => (
                        self.reader.global(global.source, instance, layout, None),
                        type_,
                    ),
                    _ => return Ok(None),
                };
                Ok(match self.reader.layout_stop(work, call, type_)? {
                    Some(crate::layout::Stop::Missing(missing)) => Some(missing),
                    _ => None,
                })
            }
            _ => Ok(None),
        }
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
        // An array fits the list of its cells (`language/memory.md`,
        // Arrays).
        if comparison == Comparison::Fits
            && let Some((array, instance, [held, _])) = self.reader.array_parts(work, left)?
            && self.reader.array_parts(work, right)?.is_none()
            && let Some(cells) = self.reader.cells_type(work, array, instance, held)?
        {
            return self.compare(work, depth, cells, right, Comparison::Same);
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
                if !self.levels_aside
                    && let Some(needs) = &mut self.needs
                {
                    needs.push(Need::Level(AtMost {
                        lower: left_level,
                        upper: right_level,
                    }));
                    if comparison == Comparison::Same {
                        needs.push(Need::Level(AtMost {
                            lower: right_level,
                            upper: left_level,
                        }));
                    }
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
                let kept = self.reader;
                let same = match self.binders_same(work, depth, left_closure, right_closure)? {
                    Some(variables) => {
                        let left_result = self.reader.result(work, left_closure, &variables)?;
                        let right_result = self.reader.result(work, right_closure, &variables)?;
                        self.compare(
                            work,
                            depth + variables.len() as u32,
                            left_result,
                            right_result,
                            comparison,
                        )?
                    }
                    None => false,
                };
                self.reader = kept;
                Ok(same)
            }
            (Node::TupleType(left_closure), Node::TupleType(right_closure)) => {
                let kept = self.reader;
                let same = self
                    .binders_same(work, depth, left_closure, right_closure)?
                    .is_some();
                self.reader = kept;
                Ok(same)
            }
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
                    global, arguments, ..
                },
                Node::Waits { .. },
            ) => self.record_eta(work, depth, global, store.list(arguments).to_vec(), right),
            (
                Node::Waits { .. },
                Node::Rigid {
                    global, arguments, ..
                },
            ) => self.record_eta(work, depth, global, store.list(arguments).to_vec(), left),
            (
                Node::Word {
                    type_: left_type,
                    negative: left_negative,
                    magnitude: left_magnitude,
                },
                Node::Word {
                    type_: right_type,
                    negative: right_negative,
                    magnitude: right_magnitude,
                },
            ) => Ok(left_negative == right_negative
                && left_magnitude == right_magnitude
                && self.compare(work, depth, left_type, right_type, Comparison::Same)?),
            (
                Node::Proof {
                    proposition: left_proposition,
                },
                Node::Proof {
                    proposition: right_proposition,
                },
            ) => self.compare(
                work,
                depth,
                left_proposition,
                right_proposition,
                Comparison::Same,
            ),
            (
                Node::Rigid {
                    global: left_global,
                    instance: left_instance,
                    arguments: left_arguments,
                },
                Node::Rigid {
                    global: right_global,
                    instance: right_instance,
                    arguments: right_arguments,
                },
            ) => {
                if left_global != right_global {
                    return Ok(false);
                }
                let left_arguments = store.list(left_arguments).to_vec();
                let right_arguments = store.list(right_arguments).to_vec();
                // An equality is at every level (`language/theory.md`,
                // Universes): two are one by their shapes.
                if self.reader.as_equality(left).is_some() {
                    let kept = std::mem::replace(&mut self.levels_aside, true);
                    let same = self.all_same(work, depth, &left_arguments, &right_arguments);
                    self.levels_aside = kept;
                    return same;
                }
                // A `type` fits another where its covariant levels are at
                // most the other's; a constructor is one with another.
                let former = matches!(
                    self.reader
                        .world
                        .source(left_global.source)
                        .declaration(left_global.member),
                    Some(Declaration::Former { .. })
                );
                let kind = if comparison == Comparison::Fits && former {
                    OneKind::Fits
                } else {
                    OneKind::Mentions
                };
                if !self.levels_aside
                    && left_instance != right_instance
                    && !self.reader.world.mentions_one(
                        left_global,
                        left_instance,
                        right_instance,
                        kind,
                    )?
                {
                    return Ok(false);
                }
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
                // are (`language/theory.md`, Universes).
                let same_head = match (left_head, right_head) {
                    (
                        Head::Global(left_global, left_instance),
                        Head::Global(right_global, right_instance),
                    ) => {
                        left_global == right_global
                            && self.mentions_one(
                                left_global,
                                (left_instance, left_spine),
                                (right_instance, right_spine),
                            )?
                    }
                    (Head::Join(left), Head::Join(right)) => {
                        self.statements_same(work, depth, left, right)?
                    }
                    // Two casts that wait, by their types and their
                    // values: no rule reads the proof.
                    (Head::Cast(left), Head::Cast(right)) => {
                        self.compare(work, depth, left.from, right.from, Comparison::Same)?
                            && self.compare(work, depth, left.to, right.to, Comparison::Same)?
                            && self.compare(
                                work,
                                depth,
                                left.value,
                                right.value,
                                Comparison::Same,
                            )?
                    }
                    (left, right) => left == right,
                };
                if !same_head {
                    return self.proofs_matched(
                        work,
                        depth,
                        (left_head, left_spine),
                        (right_head, right_spine),
                    );
                }
                self.spines_same(work, depth, left_spine, right_spine)
            }
            _ => Ok(false),
        }
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it, by its type and its
    /// mark: the variables, where every binder is one.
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
            let at = depth + index as u32;
            if !self.compare(work, at, left_type, right_type, Comparison::Same)? {
                return Ok(None);
            }
            self.reader.depth = at;
            let marks = (
                self.reader.binder_mark(left, index),
                self.reader.binder_mark(right, index),
            );
            if marks.0 != marks.1 {
                // Two marks are one where they hold a value of the type
                // alike, which the class of the type says.
                if !self.asks_at(at) {
                    return Ok(None);
                }
                let context = self.reader.context;
                if let Some(needs) = &mut self.needs {
                    needs.push(Need::Alike {
                        type_: left_type,
                        context,
                        marks,
                    });
                }
            }
            let (inside, variable) = self.reader.bound(left_type);
            self.reader = inside;
            variables.push(variable);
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
        let kept = self.reader;
        self.reader.depth = depth;
        let (inside, variables) = self.reader.under_binders(work, closure)?;
        self.reader = inside;
        let count = variables.len() as u32;
        let applied = self.reader.apply(work, function, &variables)?;
        let other = self.reader.apply(work, other, &variables)?;
        let (left, right) = if swapped {
            (other, applied)
        } else {
            (applied, other)
        };
        let same = self.compare(work, depth + count, left, right, Comparison::Same);
        self.reader = kept;
        same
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

    /// A value of a record compared with a value that waits: field by
    /// field with its projections. A constructor of any other `type` is
    /// no value that waits.
    fn record_eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        constructor: crate::values::Global,
        arguments: Vec<Value>,
        other: Value,
    ) -> Result<bool, Wrong> {
        let Some(fields) = self.reader.record_fields(constructor) else {
            return Ok(false);
        };
        if fields == 0 || fields > arguments.len() {
            return Ok(false);
        }
        let first = arguments.len() - fields;
        for (index, field) in arguments[first..].iter().enumerate() {
            let projected = self.reader.project(work, other, index as u32)?;
            if !self.compare(work, depth, *field, projected, Comparison::Same)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two statements of sequences, each under the names before it: one
    /// where they are the same statement of one term and the values of
    /// what the term can read of its scope are one. A join point or the
    /// rest of a sequence of two terms is another.
    fn statements_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Statement,
        right: Statement,
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
        }
        let store = self.reader.store();
        let (left, right) = (
            store.statement_closure(left),
            store.statement_closure(right),
        );
        if left.closure.source != right.closure.source
            || left.closure.term.structure() != right.closure.term.structure()
            || left.cursor != right.cursor
            || left.before != right.before
        {
            return Ok(false);
        }
        let block = self.reader.world.source(left.closure.source);
        let range = block.free_range(left.closure.term) + left.before;
        for index in 0..range {
            let (Some(one), Some(other)) = (
                store.lookup(left.closure.environment, index),
                store.lookup(right.closure.environment, index),
            ) else {
                return Err(Wrong::Malformed);
            };
            if !self.compare(work, depth, one, other, Comparison::Same)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two sequences stopped at a statement that takes apart one value.
    /// Of one statement of one term, they are one where they read the
    /// same of their scope; of two terms, where they take the value apart
    /// for the same constructor and have branches for the same others,
    /// and each pair of branches, and the two rests, give one value over
    /// the same new variables.
    fn takes_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Statement,
        right: Statement,
    ) -> Result<bool, Wrong> {
        if self.statements_same(work, depth, left, right)? {
            return Ok(true);
        }
        let store = self.reader.store();
        let (left, right) = (
            store.statement_closure(left),
            store.statement_closure(right),
        );
        let (left_block, right_block) = (
            self.reader.world.source(left.closure.source),
            self.reader.world.source(right.closure.source),
        );
        let (
            Form::Sequence {
                statements: left_statements,
                ..
            },
            Form::Sequence {
                statements: right_statements,
                ..
            },
        ) = (
            left_block.form(left.closure.term),
            right_block.form(right.closure.term),
        )
        else {
            return Err(Wrong::Malformed);
        };
        let (
            Some((
                SequenceStatement::Take {
                    constructor: left_constructor,
                    names: left_names,
                    hypotheses: left_hypotheses,
                    others: left_others,
                    default: left_default,
                    ..
                },
                left_next,
            )),
            Some((
                SequenceStatement::Take {
                    constructor: right_constructor,
                    names: right_names,
                    hypotheses: right_hypotheses,
                    others: right_others,
                    default: right_default,
                    ..
                },
                right_next,
            )),
        ) = (
            left_statements.read(left_statements.at(left.cursor)),
            right_statements.read(right_statements.at(right.cursor)),
        )
        else {
            return Err(Wrong::Malformed);
        };
        let arms = |others: luminus_terms::Branches<'_>, default: Option<luminus_terms::Branch>| {
            others
                .iter()
                .map(|(number, branch)| (Some(number), branch))
                .chain(default.map(|branch| (None, branch)))
                .collect::<Vec<_>>()
        };
        let left_arms = arms(left_others, left_default);
        let right_arms = arms(right_others, right_default);
        // A statement binds its fields, then a proof of each hypothesis.
        let fields = |names: usize, hypotheses: luminus_terms::Terms<'_>| {
            names.checked_sub(hypotheses.len()).ok_or(Wrong::Malformed)
        };
        let left_fields = fields(left_names.len(), left_hypotheses)?;
        if left_constructor != right_constructor
            || left_fields != fields(right_names.len(), right_hypotheses)?
            || left_arms.len() != right_arms.len()
        {
            return Ok(false);
        }
        for ((left_number, left_arm), (right_number, right_arm)) in
            left_arms.into_iter().zip(right_arms)
        {
            if left_number != right_number
                || !self.branches_same(
                    work,
                    depth,
                    (left.closure, left_block.branch_form(left_arm)),
                    (right.closure, right_block.branch_form(right_arm)),
                )?
            {
                return Ok(false);
            }
        }
        let variables: Vec<Value> = (0..left_fields as u32)
            .map(|index| store.variable(depth + index))
            .collect();
        let rest = |statement: crate::values::StatementClosure,
                    (hypotheses, names): (luminus_terms::Terms<'_>, usize),
                    next: luminus_terms::StatementCursor,
                    work: &mut Work<'_>| {
            let environment = self.reader.fields_and_proofs(
                work,
                statement.closure,
                &variables,
                left_fields,
                hypotheses,
            )?;
            self.reader.sequence_from(
                work,
                Closure {
                    environment,
                    ..statement.closure
                },
                (next.word(), statement.before + names as u32),
                None,
            )
        };
        let one = rest(left, (left_hypotheses, left_names.len()), left_next, work)?;
        let other = rest(
            right,
            (right_hypotheses, right_names.len()),
            right_next,
            work,
        )?;
        self.compare(
            work,
            depth + left_fields as u32,
            one,
            other,
            Comparison::Same,
        )
    }

    /// Two `match`es that wait on one value (`language/theory.md`,
    /// Conversion and equality). Of one term, they are one where they read
    /// the same of their scope: each variable its branches read, and a
    /// variable read only through fields at those fields. Of two terms,
    /// where they have branches for the same constructors and each pair of
    /// branches gives one value over the same new variables (`branches_same`).
    fn matches_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Closure,
        right: Closure,
    ) -> Result<bool, Wrong> {
        if left.source == right.source && left.term.structure() == right.term.structure() {
            let block = self.reader.world.source(left.source);
            let store = self.reader.store();
            for (index, field) in branches_read(block, left.term) {
                let (Some(mut one), Some(mut other)) = (
                    store.lookup(left.environment, index),
                    store.lookup(right.environment, index),
                ) else {
                    return Err(Wrong::Malformed);
                };
                if let Some(field) = field {
                    one = self.reader.project(work, one, field)?;
                    other = self.reader.project(work, other, field)?;
                }
                if !self.compare(work, depth, one, other, Comparison::Same)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        self.arms_same(work, depth, left, right)
    }

    /// Two branches, each read as evaluation reads a branch taken: its
    /// fields new variables, one for one, and each hypothesis a proof of
    /// what it states, which no rule reads.
    fn branches_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        (left, left_form): (Closure, luminus_terms::BranchForm<'_>),
        (right, right_form): (Closure, luminus_terms::BranchForm<'_>),
    ) -> Result<bool, Wrong> {
        let fields = left_form.fields();
        if fields != right_form.fields() {
            return Ok(false);
        }
        let store = self.reader.store();
        let variables: Vec<Value> = (0..fields as u32)
            .map(|index| store.variable(depth + index))
            .collect();
        let read = |closure: Closure, form: luminus_terms::BranchForm<'_>, work: &mut Work<'_>| {
            let environment = self.reader.fields_and_proofs(
                work,
                closure,
                &variables,
                fields,
                form.hypotheses,
            )?;
            self.reader.evaluate(
                work,
                closure.source,
                closure.instance,
                environment,
                form.body,
            )
        };
        let one = read(left, left_form, work)?;
        let other = read(right, right_form, work)?;
        self.compare(work, depth + fields as u32, one, other, Comparison::Same)
    }

    /// Two `match`es of two terms, branch by branch.
    fn arms_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Closure,
        right: Closure,
    ) -> Result<bool, Wrong> {
        let left_block = self.reader.world.source(left.source);
        let right_block = self.reader.world.source(right.source);
        let (
            Form::Match {
                branches: left_branches,
                default: left_default,
                ..
            },
            Form::Match {
                branches: right_branches,
                default: right_default,
                ..
            },
        ) = (left_block.form(left.term), right_block.form(right.term))
        else {
            return Err(Wrong::Malformed);
        };
        let left_arms: Vec<(Option<u32>, luminus_terms::Branch)> = left_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(left_default.map(|branch| (None, branch)))
            .collect();
        let right_arms: Vec<(Option<u32>, luminus_terms::Branch)> = right_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(right_default.map(|branch| (None, branch)))
            .collect();
        if left_arms.len() != right_arms.len() {
            return Ok(false);
        }
        for ((left_number, left_arm), (right_number, right_arm)) in
            left_arms.into_iter().zip(right_arms)
        {
            if left_number != right_number
                || !self.branches_same(
                    work,
                    depth,
                    (left, left_block.branch_form(left_arm)),
                    (right, right_block.branch_form(right_arm)),
                )?
            {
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

    /// Two `match`es on proofs of one proposition, by their motives and
    /// branches only: each value that waits at its first `match` on a
    /// proof, and what is done to each after it.
    fn proofs_matched(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        (left_head, left_spine): (Head, Spine),
        (right_head, right_spine): (Head, Spine),
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        let left = store.eliminations(left_spine);
        let right = store.eliminations(right_spine);
        let first = |eliminations: &[Elimination]| {
            eliminations
                .iter()
                .position(|elimination| matches!(elimination, Elimination::Match(_)))
        };
        let (Some(left_at), Some(right_at)) = (first(&left), first(&right)) else {
            return Ok(false);
        };
        let scrutinee = |head, eliminations: &[Elimination]| {
            let mut spine = Spine::NONE;
            for elimination in eliminations {
                spine = store.extend(spine, *elimination);
            }
            store.value(Node::Waits { head, spine })
        };
        if !self.known_proof(work, scrutinee(left_head, &left[..left_at]))?
            || !self.known_proof(work, scrutinee(right_head, &right[..right_at]))?
        {
            return Ok(false);
        }
        self.eliminations_same(work, depth, &left[left_at..], &right[right_at..])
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
        self.eliminations_same(work, depth, &left, &right)
    }

    fn eliminations_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: &[Elimination],
        right: &[Elimination],
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        if left.len() != right.len() {
            return Ok(false);
        }
        for (&left, &right) in left.iter().zip(right) {
            let same = match (left, right) {
                (Elimination::Apply(left), Elimination::Apply(right)) => {
                    let left = store.list(left).to_vec();
                    let right = store.list(right).to_vec();
                    self.all_same(work, depth, &left, &right)?
                }
                (Elimination::Project(left), Elimination::Project(right)) => left == right,
                (
                    Elimination::Field { field: left, .. },
                    Elimination::Field { field: right, .. },
                ) => left == right,
                (Elimination::Match(left), Elimination::Match(right)) => {
                    self.matches_same(work, depth, left, right)?
                }
                (Elimination::Take(left), Elimination::Take(right)) => {
                    self.takes_same(work, depth, left, right)?
                }
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The variables of its scope the branches of a `match` read, by index
/// from the innermost, each with the one field it is read at where every
/// read of it is a projection of that field. The scrutinee is not walked:
/// its value is compared as what the `match` waits on, and the motive is
/// no part of the value. A walk of the branches on a stack of its own,
/// flat.
///
/// Time: O(the nodes of the branches). Space: the variables read.
fn branches_read(
    block: &luminus_terms::Block,
    term: luminus_terms::Term,
) -> Vec<(u32, Option<u32>)> {
    let mut pending: Vec<(luminus_terms::Term, u32)> = Vec::new();
    if let Form::Match {
        branches, default, ..
    } = block.form(term)
    {
        for branch in branches.iter().map(|(_, branch)| branch).chain(default) {
            pending.extend(block.branch_form(branch).parts());
        }
    }
    // The field each variable is read at, or none where it is read whole.
    let mut read: Vec<(u32, Option<u32>)> = Vec::new();
    let mut note =
        |index: u32, field: Option<u32>| match read.iter_mut().find(|(at, _)| *at == index) {
            Some((_, kept)) if *kept != field => *kept = None,
            Some(_) => {}
            None => read.push((index, field)),
        };
    while let Some((term, under)) = pending.pop() {
        match block.form(term) {
            Form::Variable(index) if index >= under => note(index - under, None),
            Form::Projection { value, field } => match block.form(value) {
                Form::Variable(index) if index >= under => note(index - under, Some(field)),
                _ => pending.push((value, under)),
            },
            form => form.parts(|branch| block.branch_form(branch), &mut |part, inside| {
                pending.push((part, under + inside));
            }),
        }
    }
    read.sort_unstable();
    read
}
