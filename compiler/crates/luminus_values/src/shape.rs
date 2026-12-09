//! The shape of a value as it stands: what it is written as, its head,
//! the member a call or a constructor names and the shapes of its
//! arguments, a number by its words, an integer of a fixed type by its
//! type, its sign and its words, a list by its type and its items, each
//! node numbered once in a table (`Shapes`), so that two values of one
//! shape are one number however many times evaluation made them. Equal by
//! its shape is the same object: an answer found for a shape serves
//! wherever the shape is met.
//!
//! A shape looks into a local, a number, a list, a constructor or a
//! member that never unfolds at its arguments, a call of a definition or
//! of a member with no body at its arguments, and a field of one of
//! those. Any other value is its own shape (`Itself`): a function, a
//! suspension not forced yet, a tuple. A table for the atoms of the
//! arithmetic (`Shapes::of_atoms`) reads two things more, as conversion
//! compares them: a mention by its member alone, its reading, the levels
//! it is read at, told apart by whoever finds a value by its shape, with
//! a comparison as written; and a case that waits by its term and its
//! cursor, what it waits on and what its sequence reads of its
//! environment from there, each value it reads whole or at the field it
//! reads (`reads.rs`), which is when two such cases of one term are one
//! (`luminus_rules_conversion`, `matches.rs`, `reads_begin`). So two values of
//! one shape are one value up to conversion, and two of different shapes
//! may still be one after computing, which a shape does not say. Nothing
//! is computed but the field a case reads of a value.
//!
//! Its cost follows what is new: each value is read once in a table,
//! its nodes taken from a stack of their own, so a value nested deep
//! nests nothing here.
//!
//! A table keyed by values lasts while they do. A table held across the
//! steps of a check comes back to a mark where the region does
//! (`Shapes::mark`, `truncate`): a rollback takes back the values made
//! since, and their handles are given again. No collection moves a value
//! such a table holds, since whoever holds one reads values outside the
//! runs of the machine, and a run moves only what it made.
//!
//! Time: O(the nodes of the value not shaped before in the table), each
//! O(its arguments, or what its term reads) and one lookup; coming back
//! to a mark, O(what was numbered since). Space: one entry for each value
//! shaped and each shape.

use crate::value::ValueForm;
use luminus_structures::Map;

use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{
    Arguments, Elimination, Head, Instance, ListItems, LiteralNode, Mention, Value,
};
use luminus_terms::{Member, Term, TermBuilder};

/// The shapes a reading met, each numbered once.
#[derive(Default)]
pub struct Shapes {
    numbers: Map<Shape, u32>,
    of: Map<Value, u32>,
    /// What each case that waits reads, where the table reads it: its
    /// term, cursor and block, and each value with the field it is read
    /// at.
    cases: Map<Value, CaseRead>,
    /// Whether the table is of atoms: two mentions of one member under
    /// two readings are one shape, and a case is read by its term.
    of_atoms: bool,
}

/// Where a table stood, to come back to (`Shapes::truncate`).
#[must_use]
#[derive(Clone, Copy)]
pub struct ShapesMark {
    numbers: usize,
    of: usize,
    cases: usize,
}

/// The block of a term, the term and the cursor of a case in it.
type CaseKey = (usize, Term, u32);

/// What a case that waits is read by: its key, and each value the
/// sequence reads with the field it is read at.
type CaseRead = (CaseKey, Vec<(Value, u32)>);

/// One node of a shape, its parts by their numbers.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Shape {
    /// A value the shape does not look into.
    Itself(Value),
    /// A closed number, by its words.
    Number(Vec<u32>),
    /// A closed number more than a value.
    Offset(Vec<u32>, u32),
    /// An integer of a fixed type, by the shape of the type, its sign and
    /// its words.
    Word(u32, bool, Vec<u32>),
    /// A list of a type, by the shape of the type and of each item.
    List(u32, Vec<u32>),
    /// A list of a type of one item a closed number of times.
    Repeated(u32, u32, Vec<u32>),
    /// A member that never unfolds, bare or at its arguments.
    Rigid(MentionKey, Option<Vec<u32>>),
    /// A definition or a member with no body, mentioned.
    Mentioned(MentionKey),
    /// A call of what a shape is, at its arguments.
    Applied(u32, Vec<u32>),
    /// A field of what a shape is.
    Field(u32, u32),
    /// A case of a term of a block that waits on what a shape is,
    /// reading values of those shapes at those fields.
    Cased(CaseKey, u32, Vec<(u32, u32)>),
}

/// What a mention is read by: its member in its block, and its reading
/// where the table tells two readings apart.
type MentionKey = (Option<Instance>, usize, Member);

/// Where the table stands is its lengths. O(1) to mark and to keep.
impl luminus_structures::Part for Shapes {
    type Mark = ShapesMark;

    fn mark(&mut self) -> ShapesMark {
        ShapesMark {
            numbers: self.numbers.len(),
            of: self.of.len(),
            cases: self.cases.len(),
        }
    }

    fn keep(&mut self, _: ShapesMark) {}

    /// Comes back to a mark: what was numbered and shaped since goes. A
    /// value shaped since names a shape numbered before or since, never
    /// one the other way, so what stays names only what stays. O(what
    /// was numbered and shaped since).
    fn back(&mut self, mark: ShapesMark) {
        self.numbers.truncate(mark.numbers);
        self.of.truncate(mark.of);
        self.cases.truncate(mark.cases);
    }
}

impl Shapes {
    /// A table where two values of one shape are one value.
    #[must_use]
    pub fn exact() -> Self {
        Self::default()
    }

    /// A table of the atoms of the arithmetic: two mentions of one member
    /// are one shape whatever their readings, whose levels a comparison
    /// as written tells apart, and a case that waits is read by its term
    /// and what it reads.
    #[must_use]
    pub fn of_atoms() -> Self {
        Self {
            of_atoms: true,
            ..Self::default()
        }
    }

    fn number(&mut self, shape: Shape) -> u32 {
        let next = self.numbers.len() as u32;
        *self.numbers.entry(shape).or_insert(next)
    }
}

impl<'s> State<'s> {
    /// The number of the shape of a value in a table. O(the nodes of the
    /// value not shaped before in it).
    ///
    /// # Errors
    ///
    /// At the bound of the check, where a field a `match` reads is taken,
    /// and `Malformed` where a run of arguments is not filled.
    // tidy(ends): each value shaped once, by `shapes.of`
    pub fn shape_number(
        &mut self,
        work: &TermBuilder<'s>,
        shapes: &mut Shapes,
        value: Value,
    ) -> Result<u32, Wrong> {
        if let Some(&known) = shapes.of.get(&value) {
            return Ok(known);
        }
        // Each value is shaped once its parts are: a value is pushed, its
        // parts after it, and it is shaped when met again with them done.
        let mut pending = vec![(value, false)];
        while let Some((at, parts_done)) = pending.pop() {
            if shapes.of.contains_key(&at) {
                continue;
            }
            if !parts_done {
                let parts = self.shaped_parts(work, shapes, at)?;
                let missing: Vec<Value> = parts
                    .into_iter()
                    .filter(|part| !shapes.of.contains_key(part))
                    .collect();
                if !missing.is_empty() {
                    pending.push((at, true));
                    pending.extend(missing.into_iter().map(|part| (part, false)));
                    continue;
                }
            }
            let number = match at.as_it_stands() {
                // A suspension forced is its value.
                ValueForm::Suspended(suspended) => match self.region[suspended].forced {
                    Some(forced) => shapes.of[&forced],
                    None => shapes.number(Shape::Itself(at)),
                },
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Neutral(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => {
                    let shape = self.shape_of(shapes, at)?;
                    shapes.number(shape)
                }
            };
            shapes.of.insert(at, number);
        }
        Ok(shapes.of[&value])
    }

    /// The number of the shape of a member at the values given it, the
    /// runs of a call one after the other: a call at its keys and then at
    /// the rest is the call at them all, and the shape of a rigid value
    /// of the member at those values. O(the values not shaped before in
    /// the table).
    ///
    /// # Errors
    ///
    /// As `shape_number`.
    pub fn call_shape_number(
        &mut self,
        work: &TermBuilder<'s>,
        shapes: &mut Shapes,
        mention: Mention,
        arguments: &[Value],
    ) -> Result<u32, Wrong> {
        let mut parts = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            parts.push(self.shape_number(work, shapes, argument)?);
        }
        let key = self.mention_key(shapes, mention);
        Ok(shapes.number(Shape::Rigid(key, Some(parts))))
    }

    /// Forces each suspension the shape of a value would look into, so
    /// that the value is shaped by what each computes to and not as a
    /// suspension of its own: what a reader that reads the whole value
    /// computes anyway, as a decider reads a goal. Each value is read
    /// once. O(the nodes of the value, and forcing each suspension in it).
    ///
    /// # Errors
    ///
    /// As `shape_number`, and what forcing refuses.
    // tidy(ends): each value read once, by `read`
    pub fn forced_to_shape(&mut self, work: &TermBuilder<'s>, value: Value) -> Result<(), Wrong> {
        let mut read = luminus_structures::Set::new();
        let mut pending = vec![value];
        // The parts are read through a table of their own, kept by no one.
        let mut parts_read = Shapes::exact();
        while let Some(at) = pending.pop() {
            if !read.insert(at) {
                continue;
            }
            let at = match at.as_it_stands() {
                ValueForm::Suspended(suspended) => match self.region[suspended].forced {
                    Some(forced) => forced,
                    None => self.force(work, at)?,
                },
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Constructed(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Neutral(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => at,
            };
            pending.extend(self.shaped_parts(work, &mut parts_read, at)?);
        }
        Ok(())
    }

    /// The values a shape of a value is made of.
    fn shaped_parts(
        &mut self,
        work: &TermBuilder<'s>,
        shapes: &mut Shapes,
        value: Value,
    ) -> Result<Vec<Value>, Wrong> {
        let region = &self.region;
        Ok(match value.as_it_stands() {
            ValueForm::Literal(literal) => match region[literal] {
                LiteralNode::Natural { .. } => Vec::new(),
                LiteralNode::Offset { rest, .. } => vec![rest],
                LiteralNode::Word { of, .. } => vec![of],
                LiteralNode::List { of, items } => {
                    let mut parts = vec![Value::rigid(of)];
                    match items {
                        ListItems::Each(items) => parts.extend(self.run(items)?),
                        ListItems::Repeated { item, .. } => parts.push(item),
                    }
                    parts
                }
            },
            ValueForm::Rigid(rigid) => match region[rigid].arguments {
                Some(arguments) => self.run(arguments)?,
                None => Vec::new(),
            },
            ValueForm::Constructed(constructed) => self.run(region[constructed].arguments())?,
            ValueForm::Neutral(neutral) => {
                let node = region[neutral];
                let mut parts = Vec::new();
                match (node.head, node.of) {
                    (Head::Member(rigid), None) => parts.push(Value::rigid(rigid)),
                    (_, Some(of)) => parts.push(Value::neutral(of)),
                    _ => {}
                }
                match node.elimination {
                    Some(Elimination::Apply(arguments)) => parts.extend(self.run(arguments)?),
                    Some(Elimination::Case(closure, cursor)) if shapes.of_atoms => {
                        if let Some(read) = self.case_reads(work, closure, cursor)? {
                            parts.extend(read.1.iter().map(|&(read, _)| read));
                            // A value pushed twice is read once, so the table
                            // only grows, as `truncate` asks.
                            shapes.cases.entry(value).or_insert(read);
                        }
                    }
                    _ => {}
                }
                parts
            }
            ValueForm::Suspended(suspended) => region[suspended].forced.into_iter().collect(),
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Over(_) => Vec::new(),
        })
    }

    /// What a case that waits is compared at: its key, and each value
    /// its sequence reads of its environment from the case on, the names
    /// bound before it among them, taken at the field it is read at. None
    /// where the term may read all it sees.
    fn case_reads(
        &mut self,
        work: &TermBuilder<'s>,
        closure: crate::value::Closure,
        cursor: u32,
    ) -> Result<Option<CaseRead>, Wrong> {
        let node = self.region[closure];
        if self.reads(work, node, Some(cursor))?.is_none() {
            return Ok(None);
        }
        let before = self.names_before(work, node, cursor)?;
        let reads = self.term_reads(work, node, before, Some(cursor))?;
        let mut read = Vec::with_capacity(reads.count() as usize);
        for at in 0..reads.count() {
            let (mut value, field) = self.read_at(reads, node.environment, at)?;
            if field != crate::reads::WHOLE {
                value = self.project(work, value, field)?;
            }
            read.push((value, field));
        }
        let block = self.block_key(self.region[node.instance].source);
        Ok(Some(((block, node.term, cursor), read)))
    }

    /// What a mention is read by in a table: its member in its block,
    /// and its reading where the table tells two readings apart.
    fn mention_key(&self, shapes: &Shapes, mention: Mention) -> MentionKey {
        let global = mention.global();
        (
            (!shapes.of_atoms).then_some(mention.reading()),
            self.block_key(global.source),
            global.member,
        )
    }

    /// The node of the shape of a value whose parts are shaped.
    ///
    /// # Errors
    ///
    /// `Malformed` where a run of its arguments is not filled (`run`).
    fn shape_of(&self, shapes: &mut Shapes, value: Value) -> Result<Shape, Wrong> {
        let of = |shapes: &Shapes, part: Value| shapes.of[&part];
        let region = &self.region;
        if let Some(node) = value.as_it_stands().application(region) {
            let arguments = match node.arguments {
                Some(arguments) => Some(
                    self.run(arguments)?
                        .iter()
                        .map(|&part| of(shapes, part))
                        .collect(),
                ),
                None => None,
            };
            return Ok(Shape::Rigid(
                self.mention_key(shapes, node.mention),
                arguments,
            ));
        }
        Ok(match value.as_it_stands() {
            ValueForm::Literal(literal) => match region[literal] {
                LiteralNode::Natural { magnitude, .. } => {
                    Shape::Number(region.words(magnitude).to_vec())
                }
                LiteralNode::Offset { by, rest, .. } => {
                    Shape::Offset(region.words(by).to_vec(), of(shapes, rest))
                }
                LiteralNode::Word {
                    of: type_,
                    negative,
                    magnitude,
                } => Shape::Word(
                    of(shapes, type_),
                    negative,
                    region.words(magnitude).to_vec(),
                ),
                LiteralNode::List { of: type_, items } => {
                    let type_ = of(shapes, Value::rigid(type_));
                    match items {
                        ListItems::Each(items) => Shape::List(
                            type_,
                            self.run(items)?
                                .iter()
                                .map(|&item| of(shapes, item))
                                .collect(),
                        ),
                        ListItems::Repeated { item, count } => {
                            Shape::Repeated(type_, of(shapes, item), region.words(count).to_vec())
                        }
                    }
                }
            },
            ValueForm::Neutral(neutral) => {
                let node = region[neutral];
                let below = match (node.head, node.of) {
                    (_, Some(below)) => Some(of(shapes, Value::neutral(below))),
                    (Head::Definition(mention), None) => {
                        let key = self.mention_key(shapes, mention);
                        Some(shapes.number(Shape::Mentioned(key)))
                    }
                    (Head::Member(rigid), None) => Some(of(shapes, Value::rigid(rigid))),
                    (Head::Local(local), None) => {
                        Some(shapes.number(Shape::Itself(Value::local(local))))
                    }
                    _ => None,
                };
                match (below, node.elimination) {
                    (Some(below), None) => Shape::Applied(below, Vec::new()),
                    (Some(below), Some(Elimination::Apply(arguments))) => Shape::Applied(
                        below,
                        self.run(arguments)?
                            .iter()
                            .map(|&part| of(shapes, part))
                            .collect(),
                    ),
                    (Some(below), Some(Elimination::Project(field))) => Shape::Field(below, field),
                    (Some(below), Some(Elimination::Case(..))) => {
                        match shapes.cases.get(&value).cloned() {
                            Some((key, read)) => Shape::Cased(
                                key,
                                below,
                                read.into_iter()
                                    .map(|(part, field)| (of(shapes, part), field))
                                    .collect(),
                            ),
                            None => Shape::Itself(value),
                        }
                    }
                    _ => Shape::Itself(value),
                }
            }
            // A member applied is read above.
            ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => Shape::Itself(value),
        })
    }

    /// The values of a run of arguments, each given.
    ///
    /// # Errors
    ///
    /// `Malformed` where one is not: a node is made over a run only once
    /// the run is filled, so a shape never stands for a shorter one.
    fn run(&self, arguments: Arguments) -> Result<Vec<Value>, Wrong> {
        self.region
            .arguments(arguments)
            .map(|value| value.ok_or(Wrong::malformed()))
            .collect()
    }
}
