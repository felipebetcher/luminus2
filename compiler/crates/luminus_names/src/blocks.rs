//! The grouping of the statements of a file into blocks.
//!
//! A block is the statements that mention one another, through a forward
//! declaration: a strongly connected part of the graph whose nodes are
//! the statements of the top level, a declaration and its definition
//! being one node, and whose edges go from a statement to the statement
//! that brought into scope each name it mentions (`language/theory.md`,
//! Universes). A statement mentions a name where the name stands where
//! an expression stands and no binder, pattern, binding, label or loop
//! around it binds it. A constructor after a dot, a field, the label of
//! an entry and the name a binder binds are no mentions. The statement is
//! walked with the names its locals hide: a stack of the names bound, and
//! for each name how many times it is hidden, so entering a scope,
//! leaving one and asking a name are O(1) (the ribs of rustc's resolver,
//! `rustc_resolve/src/late.rs`, kept as one stack since only the names
//! followed are kept).
//!
//! A name is in scope from the statement after the one that writes it,
//! so an edge goes back in the file, but for a definition, which is one
//! node with its declaration: only a declaration closes a cycle. A
//! statement that stands between a declaration and its definition and
//! that the cycle does not mention back is a block of its own.
//!
//! **A stretch.** A declaration ahead whose attribute puts its definition
//! in a table the checker reads where no name shows it, an instance or a
//! role (`attribute_names.rs`, `read_through_a_table`), is read from its
//! declaration on, by statements that mention nothing of it
//! (`language/tokens.md`, From where an instance counts). So the
//! statements from it to its definition, the first that defines its name,
//! are its **stretch**: each mentions the declaration and is mentioned by
//! it, two edges, and the parts found below make them one block with
//! whatever else they reach. A stretch met inside another, nested or
//! overlapping, joins it and carries it to the later of the two ends, so
//! each statement gets its two edges once, to the first declaration of
//! the stretch it stands in. A declaration that no definition follows
//! opens none. As Agda's nice declarations infer a mutual block from a
//! signature to its definition (`Agda.Syntax.Concrete.Definitions`,
//! `inferMutualBlocks`), but only for a declaration a table reads: one
//! that only names read keeps the finer blocks of the mentions.
//!
//! **The order.** A block ends at the last statement among its own and
//! those of the blocks it mentions, and the blocks come in the order of
//! their ends, a block after those it mentions. So a block stands after
//! everything it reads, and where a block stands is read off the source:
//! at the statement where it and all it mentions are written. The parts
//! are found by `luminus_structures::strongly_connected`, and ordered by
//! taking, among the blocks whose mentions are all placed, the one that
//! ends first (Kahn 1962, with a heap).
//!
//! The same walk reads the paths of a file that start at a root
//! (`reaches`): the modules a file reaches are known from its syntax
//! alone, before anything is checked_block, since a name a statement of the
//! top level writes hides a root from the statement after it whatever
//! the statement turns out to be.
//!
//! The walk of a statement that follows its writes also reads, for each
//! binder, the paths from it that take an address, and for each value a
//! `match` or a binding with `else` takes apart that is a name, the value
//! the name stands for (`Uses`): the scopes are the walk's, so a binder is
//! found as the checker finds it.
//!
//! Time: O(the nodes of the file + the mentions), each statement walked
//! once with a stack of its own and none of the thread, O(the statements
//! and their attributes) for the stretches, at most two edges a
//! statement, and O(blocks log blocks) for the order. Space: the names of the file,
//! the mentions and the edges of the stretches.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use luminus_structures::strongly_connected;

use luminus_structures::{Map, Set};

use crate::attribute_names;
use crate::names::At;
use luminus_abstract_syntax::{
    BinderForm, Children, Declaring, Expression, FunctionWritten, Name, Node, OfPlace, Postfix,
    Statement, StatementForm, Step,
};

/// The statements of one block, by their place in the file, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockSource {
    pub statements: Vec<u32>,
}

enum Role<'s> {
    Declares(&'s str),
    Defines(&'s str),
    Other,
}

fn role(statement: Statement<'_>) -> Role<'_> {
    match statement.statement(statement.root()).declaring() {
        Some(Declaring::Declaration { name, .. }) => Role::Declares(statement.text(name)),
        Some(Declaring::Definition { name, .. } | Declaring::External { name, .. }) => {
            Role::Defines(statement.text(name))
        }
        None => Role::Other,
    }
}

/// A piece of the walk of a statement.
enum Work<'s> {
    Expression(Node),
    /// A statement of a block: what it binds is bound for those after it.
    Statement(Node),
    /// A branch, and the value its rows take apart: its pattern is bound
    /// for its body.
    Branch(Node, Node),
    /// The binders of a list in order, each bound for those after it,
    /// then what stands under them all.
    Binders(Children<'s>, Option<Node>),
    /// A scope of its own for the binders of a list and what stands under
    /// them.
    Scope(Children<'s>, Option<Node>),
    /// A name bound from here to the end of the scope.
    Bind(Name),
    /// The names a pattern binds, bound from here to the end of the scope.
    Pattern(Node),
    /// The end of a scope: the names bound past this many are let go.
    Leave(usize),
    /// The end of a block, a `match`, a `loop` or a function, whose
    /// writes are followed.
    Close,
    /// `self`, which a `function` binds for its body.
    BindSelf,
}

/// The names followed that are hidden where the walk stands.
struct Hidden<'a, 's> {
    followed: &'a dyn Fn(&str) -> bool,
    /// The names followed that a local binds, innermost last.
    bound: Vec<&'s str>,
    /// How many locals hide each.
    // tidy(table): no answer: how many locals hide each name followed, where the walk of the syntax
    // stands
    times: Map<&'s str, u32>,
    /// Where writes are followed: the place in `bound` of each local of
    /// each name, innermost last.
    // tidy(table): no answer: where each local of each name followed was bound, where the walk of
    // the syntax stands
    places: Option<Map<&'s str, Vec<u32>>>,
    /// Where writes are followed: the name of the binder of each local
    /// of `bound`, none for `self`.
    binders: Vec<Option<Name>>,
}

impl<'s> Hidden<'_, 's> {
    fn bind(&mut self, name: &'s str, binder: Option<Name>) {
        if (self.followed)(name) {
            if let Some(places) = &mut self.places {
                places
                    .entry(name)
                    .or_default()
                    .push(self.bound.len() as u32);
                self.binders.push(binder);
            }
            self.bound.push(name);
            *self.times.entry(name).or_insert(0) += 1;
        }
    }

    fn leave(&mut self, depth: usize) {
        self.binders.truncate(depth);
        for name in self.bound.drain(depth..) {
            if let Some(times) = self.times.get_mut(name) {
                *times -= 1;
            }
            if let Some(places) = &mut self.places
                && let Some(at) = places.get_mut(name)
            {
                at.pop();
            }
        }
    }

    /// Where the innermost local of a name was bound; none where the
    /// statement binds none.
    fn place(&self, name: &str) -> Option<u32> {
        self.places.as_ref()?.get(name)?.last().copied()
    }

    /// The name of the binder of the innermost local of a name, where
    /// writes are followed; none where the statement binds none.
    fn binder(&self, name: &str) -> Option<Name> {
        self.binders
            .get(self.place(name)? as usize)
            .copied()
            .flatten()
    }

    fn mentions(&self, name: &str) -> bool {
        (self.followed)(name) && self.times.get(name).is_none_or(|times| *times == 0)
    }
}

/// The writes of a statement, followed through its parts: for each
/// block, `match`, `loop`, lambda and function of it, the names written
/// inside it that it does not bind (`language/syntax.md`, Blocks).
struct Writes<'s> {
    /// The parts open where the walk stands, each with how many locals
    /// were bound when it opened, innermost last.
    open: Vec<(Node, usize)>,
    uses: Uses<'s>,
    /// The value each binder that names a whole value stands for, and
    /// the binders it was followed through, itself last.
    // tidy(table): no answer: the value each binder that names a whole value stands for, as the
    // walk of the syntax followed it
    stands: Map<Name, (Node, Vec<Name>)>,
    /// What `Uses::stands_for` holds before the writes are known: each
    /// value taken apart, the value it stands for and the binders that
    /// gave it.
    // tidy(table): no answer: each value taken apart, with what it stands for, as the walk of the
    // syntax followed it
    taken: Map<Node, (Node, Vec<Name>)>,
    /// The binders some write gives a whole new value.
    // tidy(table): no answer: the binders some write gives a whole new value, as the walk of the
    // syntax found them
    rewritten: Set<Name>,
}

/// What a statement does with its locals, read off its syntax once.
#[derive(Default)]
pub struct Uses<'s> {
    /// The names each block, `match`, `loop`, lambda and function of the
    /// statement writes and does not bind, in the order of their first
    /// write.
    // tidy(table): an answer read again: the names each part of the statement writes and does not
    // bind, read off the statement as written, which nothing changes
    pub written: Map<Node, Vec<Written<'s>>>,
    /// For each binder, by its name as written, the paths from it that
    /// take an address (`language/memory.md`, A local with an address):
    /// fields, then `.pointer` or an index. Whether one goes through a
    /// `Pointer`, and so takes no address of the binder, is told by the
    /// types where the binder is bound (`luminus_checker`, `place.rs`, `has_cell`).
    // tidy(table): an answer read again: the paths from each binder that take an address, read off
    // the statement as written, which nothing changes
    pub addressed: Map<Name, Vec<Addressing>>,
    /// For each value a `match` or a binding with `else` takes apart that
    /// is a name, the value the name stands for where no write changes
    /// it: a name bound to a value is that value, and the name of a row
    /// that names its whole value is the scrutinee (`language/syntax.md`,
    /// Refinement, Usage), followed through each such name.
    // tidy(table): an answer read again: the value each name taken apart stands for, read off the
    // statement as written, which nothing changes
    pub stands_for: Map<Node, Node>,
}

/// A path from a binder that takes an address: its fields, then
/// `.pointer` or an index.
#[derive(Clone)]
pub struct Addressing {
    pub fields: Vec<Name>,
    pub indexed: bool,
}

/// The path from a name that takes an address, where the steps after
/// it are fields and then `.pointer` or an index; none for any other.
fn addressing(statement: Statement<'_>, steps: impl Iterator<Item = Node>) -> Option<Addressing> {
    let mut fields = Vec::new();
    for step in steps {
        match statement.postfix(step).of_place() {
            Some(OfPlace::Step(Step::Field(name))) => fields.push(name),
            Some(OfPlace::Pointer) => {
                return Some(Addressing {
                    fields,
                    indexed: false,
                });
            }
            Some(OfPlace::Step(Step::Index(_))) => {
                return Some(Addressing {
                    fields,
                    indexed: true,
                });
            }
            Some(OfPlace::Step(Step::Dereference)) | None => return None,
        }
    }
    None
}

/// A name a part writes, and whether some write of it there is of the
/// name whole, `mutable x = e;`, or each is by a path, `mutable x.f = e;`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Written<'s> {
    pub name: &'s str,
    pub whole: bool,
}

impl<'s> Writes<'s> {
    /// The value a value stands for where the walk stands, and the
    /// binders that gave it: the value itself where it is no name of a
    /// binder that names a whole value. O(the binders followed).
    fn standing(
        &self,
        statement: Statement<'_>,
        hidden: &Hidden<'_, '_>,
        value: Node,
    ) -> (Node, Vec<Name>) {
        if let Some(name) = statement.expression(value).name()
            && let Some(binder) = hidden.binder(statement.text(name))
            && let Some(stood) = self.stands.get(&binder)
        {
            return stood.clone();
        }
        (value, Vec::new())
    }

    /// A value a `match` or a binding with `else` takes apart, read
    /// where the walk stands.
    fn taken_apart(&mut self, statement: Statement<'_>, hidden: &Hidden<'_, '_>, value: Node) {
        let stood = self.standing(statement, hidden, value);
        if stood.0 != value {
            self.taken.insert(value, stood);
        }
    }

    /// The names a pattern gives the whole of `value`, read where the
    /// walk stands: the name of a bare binder and the name `as` gives.
    fn names_whole(
        &mut self,
        statement: Statement<'_>,
        hidden: &Hidden<'_, '_>,
        pattern: Node,
        value: Node,
    ) {
        let form = statement.pattern(pattern);
        for name in form.binder_name().into_iter().chain(form.alias()) {
            let (stood, mut through) = self.standing(statement, hidden, value);
            through.push(name);
            self.stands.insert(name, (stood, through));
        }
    }

    /// What `Uses::stands_for` holds once every write is known: no value
    /// that a binder some write gives a new value stood for on the way.
    fn stood_for(&mut self) {
        let rewritten = &self.rewritten;
        self.uses.stands_for = self
            .taken
            .drain()
            .filter(|(_, (_, through))| !through.iter().any(|name| rewritten.contains(name)))
            .map(|(value, (stood, _))| (value, stood))
            .collect();
    }

    /// A write of `name`, whose innermost local was bound at `place`: it
    /// is written by each part open since, from the innermost out.
    /// O(the parts it crosses).
    fn write(&mut self, name: &'s str, whole: bool, place: Option<u32>) {
        for &(node, bound) in self.open.iter().rev() {
            if place.is_some_and(|place| (place as usize) < bound) || place.is_none() {
                let names = self.uses.written.entry(node).or_default();
                match names.iter_mut().find(|written| written.name == name) {
                    Some(written) => written.whole |= whole,
                    None => names.push(Written { name, whole }),
                }
            } else {
                break;
            }
        }
    }
}

/// Walks a statement and tells `found` each mention of a name `followed`
/// answers for that no local of the statement hides: its text, where it
/// is written, and what follows the name where it is the head of an
/// operand. It stops, and answers so, when `found` does. O(the nodes of
/// the statement), with a stack of its own.
fn walk<'s>(
    statement: Statement<'s>,
    followed: &dyn Fn(&str) -> bool,
    found: &mut dyn FnMut(&'s str, At, Option<Children<'s>>) -> bool,
) -> bool {
    walk_with(statement, None, followed, found, None)
}

/// Walks a part of a statement as `walk` walks a statement: each
/// mention in it that no local of the part hides.
pub fn walk_from<'s>(
    statement: Statement<'s>,
    part: Node,
    followed: &dyn Fn(&str) -> bool,
    found: &mut dyn FnMut(&'s str, At, Option<Children<'s>>) -> bool,
) -> bool {
    walk_with(statement, Some(part), followed, found, None)
}

/// What a statement does with its locals (`Uses`). O(the nodes of the
/// statement, and for each write the parts it is written by).
pub fn uses(statement: Statement<'_>) -> Uses<'_> {
    let mut writes = Writes {
        open: Vec::new(),
        uses: Uses::default(),
        stands: Map::default(),
        taken: Map::default(),
        rewritten: Set::default(),
    };
    walk_with(
        statement,
        None,
        &|_| true,
        &mut |_, _, _| false,
        Some(&mut writes),
    );
    writes.stood_for();
    writes.uses
}

/// The walk of a statement, or of `part` of it, following its writes
/// where `writes` asks.
// tidy(decides expression_hole): a form that names nothing
// tidy(decides expression_marked): the walk of what a statement mentions, which reads no mark
// tidy(ends): the syntax of the statement, a tree
fn walk_with<'s>(
    statement: Statement<'s>,
    part: Option<Node>,
    followed: &dyn Fn(&str) -> bool,
    found: &mut dyn FnMut(&'s str, At, Option<Children<'s>>) -> bool,
    mut writes: Option<&mut Writes<'s>>,
) -> bool {
    let mut hidden = Hidden {
        followed,
        bound: Vec::new(),
        times: Map::default(),
        places: writes.is_some().then(Map::default),
        binders: Vec::new(),
    };
    let mut work = Vec::new();
    match part.map_or_else(
        || statement.statement(statement.root()),
        |_| StatementForm::Error,
    ) {
        StatementForm::Definition {
            declared_type,
            value,
            ..
        } => {
            work.push(Work::Expression(value));
            work.extend(declared_type.map(Work::Expression));
        }
        StatementForm::Declaration { declared_type, .. }
        | StatementForm::External { declared_type, .. } => {
            work.push(Work::Expression(declared_type));
        }
        StatementForm::Binding { value, .. } | StatementForm::Write { value, .. } => {
            work.push(Work::Expression(value));
        }
        StatementForm::Expression(value) => work.push(Work::Expression(value)),
        StatementForm::Error => {}
    }
    work.extend(part.map(Work::Expression));
    // What is pushed last is walked first.
    while let Some(next) = work.pop() {
        match next {
            Work::Leave(depth) => hidden.leave(depth),
            Work::BindSelf => hidden.bind("self", None),
            Work::Close => {
                if let Some(writes) = &mut writes {
                    writes.open.pop();
                }
            }
            Work::Bind(name) => hidden.bind(statement.text(name), Some(name)),
            Work::Pattern(pattern) => {
                let form = statement.pattern(pattern);
                // The name `as` gives is bound after the pattern's own.
                work.extend(form.alias().map(Work::Bind));
                work.extend(form.binder_name().map(Work::Bind));
                work.extend(statement.pattern_parts(pattern).map(Work::Pattern));
            }
            Work::Branch(branch, taken) => {
                if let Some(branch) = statement.branch(branch) {
                    if let Some(writes) = &mut writes {
                        writes.names_whole(statement, &hidden, branch.pattern, taken);
                    }
                    work.push(Work::Leave(hidden.bound.len()));
                    work.push(Work::Expression(branch.body));
                    work.push(Work::Pattern(branch.pattern));
                }
            }
            Work::Scope(binders, under) => {
                work.push(Work::Leave(hidden.bound.len()));
                work.push(Work::Binders(binders, under));
            }
            Work::Binders(mut binders, under) => match binders.next() {
                None => work.extend(under.map(Work::Expression)),
                Some(binder) => {
                    work.push(Work::Binders(binders, under));
                    match statement.binder(binder) {
                        BinderForm::Binder {
                            name,
                            declared_type,
                            default,
                        } => {
                            work.push(Work::Bind(name));
                            work.extend(default.map(Work::Expression));
                            work.push(Work::Expression(declared_type));
                        }
                        BinderForm::Given { default, .. } => {
                            work.extend(default.map(Work::Expression));
                        }
                        BinderForm::Variadic | BinderForm::Error => {}
                    }
                }
            },
            Work::Statement(item) => match statement.statement(item) {
                StatementForm::Definition {
                    name,
                    declared_type,
                    value,
                    ..
                } => {
                    work.push(Work::Bind(name));
                    work.push(Work::Expression(value));
                    work.extend(declared_type.map(Work::Expression));
                }
                StatementForm::Binding {
                    pattern,
                    value,
                    exits,
                } => {
                    if let Some(writes) = &mut writes {
                        if exits.is_some() {
                            writes.taken_apart(statement, &hidden, value);
                        }
                        writes.names_whole(statement, &hidden, pattern, value);
                    }
                    work.push(Work::Pattern(pattern));
                    work.extend(
                        exits
                            .into_iter()
                            .flatten()
                            .map(|exit| Work::Branch(exit, value)),
                    );
                    work.push(Work::Expression(value));
                }
                StatementForm::Write { name, steps, value } => {
                    let written = statement.text(name);
                    if let Some(writes) = &mut writes {
                        let whole = steps.clone().next().is_none();
                        writes.write(written, whole, hidden.place(written));
                        if whole && let Some(binder) = hidden.binder(written) {
                            writes.rewritten.insert(binder);
                        }
                        if let Some(binder) = hidden.binder(written)
                            && let Some(path) = addressing(statement, steps)
                            && path.indexed
                        {
                            writes.uses.addressed.entry(binder).or_default().push(path);
                        }
                    }
                    if hidden.mentions(written) && found(written, At::Text(name.text()), None) {
                        return true;
                    }
                    work.push(Work::Expression(value));
                    for step in steps {
                        match statement.postfix(step).step() {
                            Some(Step::Index(index)) => work.push(Work::Expression(index)),
                            Some(Step::Field(_) | Step::Dereference) | None => {}
                        }
                    }
                }
                StatementForm::Expression(value) => work.push(Work::Expression(value)),
                StatementForm::Declaration { .. }
                | StatementForm::External { .. }
                | StatementForm::Error => {}
            },
            Work::Expression(node) => {
                // A part whose writes are followed: one with ends of its
                // own, and a function written with its body.
                let expression = statement.expression(node);
                if let Some(writes) = &mut writes
                    && (expression.part_with_ends().is_some()
                        || expression
                            .function()
                            .and_then(FunctionWritten::body)
                            .is_some())
                {
                    // What is pushed first is walked last.
                    work.push(Work::Close);
                    writes.open.push((node, hidden.bound.len()));
                }
                match statement.expression(node) {
                    Expression::Name(name) => {
                        let text = statement.text(name);
                        if hidden.mentions(text) && found(text, At::Text(name.text()), None) {
                            return true;
                        }
                    }
                    // `self` is a mention of the name `self`.
                    Expression::SelfValue => {
                        if hidden.mentions("self") && found("self", At::Node(node), None) {
                            return true;
                        }
                    }
                    Expression::Marked { operand, .. } => work.push(Work::Expression(operand)),
                    Expression::Operand { primary, postfixes } => {
                        let head = statement
                            .expression(primary)
                            .name()
                            .filter(|name| hidden.mentions(statement.text(*name)));
                        if let Some(name) = head
                            && found(statement.text(name), At::Text(name.text()), Some(postfixes))
                        {
                            return true;
                        }
                        if let Some(writes) = &mut writes
                            && let Some(name) = statement.expression(primary).name()
                            && let Some(binder) = hidden.binder(statement.text(name))
                            && let Some(path) = addressing(statement, postfixes)
                        {
                            writes.uses.addressed.entry(binder).or_default().push(path);
                        }
                        for postfix in postfixes {
                            match statement.postfix(postfix) {
                                Postfix::Call(entries) => {
                                    work.extend(entries.map(|entry| {
                                        Work::Expression(statement.entry(entry).value)
                                    }));
                                }
                                Postfix::Index(index) => work.push(Work::Expression(index)),
                                Postfix::Field(_)
                                | Postfix::Dereference
                                | Postfix::Pointer
                                | Postfix::Break
                                | Postfix::Constructor
                                | Postfix::Error => {}
                            }
                        }
                        if head.is_none() {
                            work.push(Work::Expression(primary));
                        }
                    }
                    Expression::Tuple { entries } => {
                        work.extend(
                            entries.map(|entry| Work::Expression(statement.entry(entry).value)),
                        );
                    }
                    Expression::List { items } => work.extend(items.map(Work::Expression)),
                    Expression::Array { item, count } => {
                        work.push(Work::Expression(count));
                        work.push(Work::Expression(item));
                    }
                    Expression::TupleType { binders } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Binders(binders, None));
                    }
                    Expression::Block { items, .. } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        let first = work.len();
                        work.extend(items.map(Work::Statement));
                        work[first..].reverse();
                    }
                    Expression::Type {
                        name,
                        parameters,
                        constructors,
                    } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        // Each constructor stands under the parameters, and
                        // its result under its own fields.
                        for constructor in constructors {
                            let form = statement.constructor(constructor);
                            if let Some(fields) = form.fields {
                                work.push(Work::Scope(fields, form.result));
                            } else {
                                work.extend(form.result.map(Work::Expression));
                            }
                        }
                        if let Some(parameters) = parameters {
                            work.push(Work::Binders(parameters, None));
                        }
                        work.extend(name.map(Work::Bind));
                    }
                    Expression::Function {
                        name,
                        binders,
                        result,
                        body,
                    } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Expression(body));
                        work.push(Work::BindSelf);
                        work.extend(name.map(Work::Bind));
                        work.push(Work::Binders(binders, result));
                    }
                    Expression::FunctionType { binders, result } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Binders(binders, result));
                    }
                    Expression::Lambda { parameters, body } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Expression(body));
                        work.extend(
                            parameters.map(|entry| Work::Pattern(statement.entry(entry).value)),
                        );
                    }
                    Expression::Match {
                        scrutinee,
                        branches,
                    } => {
                        if let Some(writes) = &mut writes {
                            writes.taken_apart(statement, &hidden, scrutinee);
                        }
                        work.extend(branches.map(|branch| Work::Branch(branch, scrutinee)));
                        work.push(Work::Expression(scrutinee));
                    }
                    Expression::Loop {
                        name,
                        invariants,
                        body,
                        ..
                    } => {
                        // The loop's name is in scope in its body alone,
                        // after its invariants (`language/syntax.md`,
                        // Definitions).
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Expression(body));
                        work.push(Work::Bind(name));
                        if let Some(invariants) = invariants {
                            work.push(Work::Binders(invariants, None));
                        }
                    }
                    Expression::Operation { operands, .. } => {
                        work.extend(operands.map(|(_, operand)| Work::Expression(operand)));
                    }
                    Expression::Literal { .. }
                    | Expression::Hole
                    | Expression::Sort
                    | Expression::SelfType
                    | Expression::Constructor { .. }
                    | Expression::Error => {}
                }
            }
        }
    }
    false
}

/// The blocks of a file, each after those it mentions.
#[must_use]
// tidy(ends): a topological order: each block is made ready once
pub fn blocks(statements: &[Statement<'_>]) -> Vec<BlockSource> {
    let count = statements.len();
    // The node of each statement: its own number, or that of the
    // declaration it defines.
    let mut node: Vec<usize> = (0..count).collect();
    // The statement that brought each name into scope, and the
    // declarations that have no definition yet.
    let mut scope: Map<&str, usize> = Map::default();
    let mut declared: Map<&str, usize> = Map::default();
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); count];
    let closes = stretches(statements);
    // The stretch open where the walk stands: the declaration that opened
    // it, and the last statement that closes a stretch met in it.
    let mut open: Option<(usize, usize)> = None;
    for (index, statement) in statements.iter().enumerate() {
        if let Role::Defines(name) = role(*statement)
            && let Some(declaration) = declared.remove(name)
        {
            node[index] = declaration;
        }
        let from = node[index];
        open = match (open, closes[index]) {
            (None, close) => close.map(|close| (index, close)),
            (Some((first, reach)), close) => {
                if from != first {
                    edges[from].push(first);
                    edges[first].push(from);
                }
                let reach = close.map_or(reach, |close| reach.max(close));
                (reach != index).then_some((first, reach))
            }
        };
        walk(
            *statement,
            &|name| scope.contains_key(name),
            &mut |name, _, _| {
                let to = node[scope[name]];
                edges[from].push(to);
                false
            },
        );
        for name in written(*statement) {
            scope.insert(statement.text(name), index);
        }
        if let Role::Declares(name) = role(*statement) {
            declared.insert(name, index);
        }
    }
    for targets in &mut edges {
        targets.sort_unstable();
        targets.dedup();
    }
    // A statement that defines a declaration is of its node, and reaches
    // nothing as a node of its own: it is a part alone, dropped below.
    let parts = strongly_connected(&edges);
    let mut part_of = vec![0; count];
    for (part, nodes) in parts.iter().enumerate() {
        for &member in nodes {
            part_of[member] = part;
        }
    }
    let mut members: Vec<Vec<u32>> = vec![Vec::new(); parts.len()];
    for index in 0..count {
        members[part_of[node[index]]].push(index as u32);
    }
    // The parts come each after those it reaches, so the end of a part is
    // known when it is met: its last statement, or the end of a part it
    // mentions where that is later.
    let mut end = vec![0u32; parts.len()];
    let mut waits = vec![0usize; parts.len()];
    let mut read_by: Vec<Vec<usize>> = vec![Vec::new(); parts.len()];
    for (part, nodes) in parts.iter().enumerate() {
        let Some(&last) = members[part].last() else {
            continue;
        };
        let mut mentioned: Vec<usize> = nodes
            .iter()
            .flat_map(|&member| edges[member].iter().map(|&to| part_of[to]))
            .filter(|&to| to != part)
            .collect();
        mentioned.sort_unstable();
        mentioned.dedup();
        end[part] = mentioned.iter().map(|&to| end[to]).fold(last, u32::max);
        waits[part] = mentioned.len();
        for to in mentioned {
            read_by[to].push(part);
        }
    }
    let last: Vec<Option<u32>> = members.iter().map(|part| part.last().copied()).collect();
    let key = |part: usize| Reverse((end[part], last[part], part));
    let mut ready: BinaryHeap<_> = (0..parts.len())
        .filter(|&part| waits[part] == 0 && !members[part].is_empty())
        .map(key)
        .collect();
    let mut found = Vec::with_capacity(parts.len());
    while let Some(Reverse((_, _, part))) = ready.pop() {
        for &reader in &read_by[part] {
            waits[reader] -= 1;
            if waits[reader] == 0 {
                ready.push(key(reader));
            }
        }
        found.push(BlockSource {
            statements: std::mem::take(&mut members[part]),
        });
    }
    found
}

/// For each declaration ahead that a table reads, the statement of the
/// definition that closes its stretch: the first after it that defines
/// its name, as the walk of `blocks` pairs them. None for every other
/// statement, and for a declaration that no definition follows.
fn stretches(statements: &[Statement<'_>]) -> Vec<Option<usize>> {
    let mut closes = vec![None; statements.len()];
    let mut declared: Map<&str, usize> = Map::default();
    for (index, statement) in statements.iter().enumerate() {
        match role(*statement) {
            Role::Defines(name) => {
                if let Some(declaration) = declared.remove(name)
                    && attribute_names::written(statements[declaration])
                        .any(|(attribute, _)| attribute.read_through_a_table())
                {
                    closes[declaration] = Some(index);
                }
            }
            Role::Declares(name) => {
                declared.insert(name, index);
            }
            Role::Other => {}
        }
    }
    closes
}

/// A path written in a file whose head is the name of a root: the
/// statement it stands in, the name, and the names of the steps that
/// follow it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathWritten {
    pub statement: u32,
    pub head: At,
    pub steps: Vec<Name>,
}

/// The paths of a file that start at a root (`language/syntax.md`,
/// Modules and visibility): a name of `roots` at the head of an operand,
/// or alone, that no local of its statement and no statement of the top
/// level before its own hides. O(the nodes of the file).
#[must_use]
pub fn reaches(statements: &[Statement<'_>], roots: &Set<&str>) -> Vec<PathWritten> {
    let mut visible = roots.clone();
    let mut paths = Vec::new();
    for (index, statement) in statements.iter().enumerate() {
        if visible.is_empty() {
            break;
        }
        walk(
            *statement,
            &|name| visible.contains(name),
            &mut |_, head, postfixes| {
                let steps = postfixes
                    .into_iter()
                    .flatten()
                    .map_while(|postfix| statement.postfix(postfix).field())
                    .collect();
                paths.push(PathWritten {
                    statement: index as u32,
                    head,
                    steps,
                });
                false
            },
        );
        for name in written(*statement) {
            visible.remove(statement.text(name));
        }
    }
    paths
}

/// The names a statement of the top level makes `public`: its name where
/// it is written `public`, and each entry of a pattern on a module written
/// `public`. Read from its syntax alone, which is how a run knows the
/// names bare in every file before it checks any (LUS1013).
#[must_use]
pub fn exported(statement: Statement<'_>) -> Vec<Name> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { name, public, .. }
        | StatementForm::Declaration { name, public, .. }
        | StatementForm::External { name, public, .. } => {
            if public {
                vec![name]
            } else {
                Vec::new()
            }
        }
        StatementForm::Binding { pattern, .. } => match statement.pattern(pattern).on_module() {
            Some(fields) => fields
                .map(|field| statement.entry(field))
                .filter(|entry| entry.public)
                .filter_map(|entry| entry.name.or(statement.pattern(entry.value).bare()))
                .collect(),
            None => Vec::new(),
        },
        StatementForm::Write { .. } | StatementForm::Expression(_) | StatementForm::Error => {
            Vec::new()
        }
    }
}

/// The names a statement of the top level writes: the name of a
/// definition or of a declaration, and each name of a pattern on a
/// module. Each is in scope from the statement after, and hides a root
/// from there on.
#[must_use]
pub fn written(statement: Statement<'_>) -> Vec<Name> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. }
        | StatementForm::Declaration { name, .. }
        | StatementForm::External { name, .. } => vec![name],
        StatementForm::Binding { pattern, .. } => statement.bound_names(pattern),
        StatementForm::Write { .. } | StatementForm::Expression(_) | StatementForm::Error => {
            Vec::new()
        }
    }
}
