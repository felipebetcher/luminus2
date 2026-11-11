//! The grouping of the statements of a file into blocks.
//!
//! One cycle of forward declarations, with each statement between a
//! declaration and its definition that mentions the cycle, is one block;
//! any other top-level statement is a block of its own
//! (`language/theory.md`, Universes). A statement mentions the cycle when
//! a name in it stands for a member of the cycle: a name where an
//! expression stands, that no binder, pattern, binding, label or loop
//! around it binds. A constructor after a dot, a field, the label of an
//! entry and the name a binder binds are no mentions. The statement is
//! walked with the names of the cycle that its locals hide: a stack of
//! the names bound, and for each name how many times it is hidden, so
//! entering a scope, leaving one and asking a name are O(1) (the ribs of
//! rustc's resolver, `rustc_resolve/src/late.rs`, kept as one stack since
//! only the names of the cycle are followed).
//!
//! A declaration between that mentions no member is passed over, and
//! joins when a member mentions or defines its name: two declarations
//! whose definitions call one another are one cycle, whichever is written
//! first. The statements after it are then looked at again.
//!
//! The blocks come in an order in which each stands after those it
//! mentions: by the last statement of each, since a statement between that
//! does not join a cycle is whole before the cycle ends.
//!
//! The same walk reads the paths of a file that start at a root
//! (`reaches`): the modules a file reaches are known from its syntax
//! alone, before anything is elaborated, since a name a statement of the
//! top level writes hides a root from the statement after it whatever
//! the statement turns out to be.
//!
//! Time: O(the nodes of the file), each statement walked once for each
//! cycle it stands inside and once more for each declaration passed over
//! before it, with a stack of its own and none of the thread. Space: the names of one cycle and the depth of one statement.

use std::collections::{HashMap, HashSet};

use luminus_syntax::{
    BinderForm, Children, Expression, Node, Pattern, Postfix, Statement, StatementForm, Token,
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
    match statement.statement(statement.root()) {
        StatementForm::Declaration { name, .. } => Role::Declares(statement.token_text(name)),
        StatementForm::Definition { name, .. } | StatementForm::External { name, .. } => {
            Role::Defines(statement.token_text(name))
        }
        _ => Role::Other,
    }
}

/// A piece of the walk of a statement.
enum Work<'s> {
    Expression(Node),
    /// A statement of a block: what it binds is bound for those after it.
    Statement(Node),
    /// A branch: its pattern is bound for its body.
    Branch(Node),
    /// The binders of a list in order, each bound for those after it,
    /// then what stands under them all.
    Binders(Children<'s>, Option<Node>),
    /// A scope of its own for the binders of a list and what stands under
    /// them.
    Scope(Children<'s>, Option<Node>),
    /// A name bound from here to the end of the scope.
    Bind(Token),
    /// The names a pattern binds, bound from here to the end of the scope.
    Pattern(Node),
    /// The end of a scope: the names bound past this many are let go.
    Leave(usize),
}

/// The names followed that are hidden where the walk stands.
struct Hidden<'a, 's> {
    names: &'a HashSet<&'a str>,
    /// The names of the cycle bound by a local, innermost last.
    bound: Vec<&'s str>,
    /// How many locals hide each.
    times: HashMap<&'s str, u32>,
}

impl<'s> Hidden<'_, 's> {
    fn bind(&mut self, name: &'s str) {
        if self.names.contains(name) {
            self.bound.push(name);
            *self.times.entry(name).or_insert(0) += 1;
        }
    }

    fn leave(&mut self, depth: usize) {
        for name in self.bound.drain(depth..) {
            if let Some(times) = self.times.get_mut(name) {
                *times -= 1;
            }
        }
    }

    fn mentions(&self, name: &str) -> bool {
        self.names.contains(name) && self.times.get(name).is_none_or(|times| *times == 0)
    }
}

/// Whether a statement mentions one of the names, where no local of the
/// statement hides it.
fn mentions(statement: Statement<'_>, names: &HashSet<&str>) -> bool {
    walk(statement, names, &mut |_, _| true)
}

/// Walks a statement and tells `found` each mention of one of the names
/// that no local of the statement hides, with what follows the name
/// where it is the head of an operand. It stops, and answers so, when
/// `found` does. O(the nodes of the statement), with a stack of its own.
pub(crate) fn walk<'s>(
    statement: Statement<'s>,
    names: &HashSet<&str>,
    found: &mut dyn FnMut(Token, Option<Children<'s>>) -> bool,
) -> bool {
    let mut hidden = Hidden {
        names,
        bound: Vec::new(),
        times: HashMap::new(),
    };
    let mut work = Vec::new();
    match statement.statement(statement.root()) {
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
    // What is pushed last is walked first.
    while let Some(next) = work.pop() {
        match next {
            Work::Leave(depth) => hidden.leave(depth),
            Work::Bind(name) => hidden.bind(statement.token_text(name)),
            Work::Pattern(pattern) => match statement.pattern(pattern) {
                Pattern::Name(name) => hidden.bind(statement.token_text(name)),
                Pattern::Constructor {
                    fields: Some(fields),
                    ..
                }
                | Pattern::UnnamedConstructor { fields }
                | Pattern::Tuple { fields } => {
                    work.extend(fields.map(|field| Work::Pattern(statement.entry(field).value)));
                }
                Pattern::Alternatives(patterns) => work.extend(patterns.map(Work::Pattern)),
                Pattern::As { pattern, name } => {
                    work.push(Work::Bind(name));
                    work.push(Work::Pattern(pattern));
                }
                Pattern::Constructor { fields: None, .. } | Pattern::Hole | Pattern::Error => {}
            },
            Work::Branch(branch) => {
                if let Some(branch) = statement.branch(branch) {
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
                    work.push(Work::Pattern(pattern));
                    work.extend(exits.into_iter().flatten().map(Work::Branch));
                    work.push(Work::Expression(value));
                }
                StatementForm::Write { name, steps, value } => {
                    if hidden.mentions(statement.token_text(name)) && found(name, None) {
                        return true;
                    }
                    work.push(Work::Expression(value));
                    for step in steps {
                        if let Postfix::Index(index) = statement.postfix(step) {
                            work.push(Work::Expression(index));
                        }
                    }
                }
                StatementForm::Expression(value) => work.push(Work::Expression(value)),
                StatementForm::Declaration { .. }
                | StatementForm::External { .. }
                | StatementForm::Error => {}
            },
            Work::Expression(node) => {
                match statement.expression(node) {
                    Expression::Name(name) => {
                        if hidden.mentions(statement.token_text(name)) && found(name, None) {
                            return true;
                        }
                    }
                    Expression::Marked { operand, .. } => work.push(Work::Expression(operand)),
                    Expression::Operand { primary, postfixes } => {
                        let head = match statement.expression(primary) {
                            Expression::Name(name)
                                if hidden.mentions(statement.token_text(name)) =>
                            {
                                Some(name)
                            }
                            _ => None,
                        };
                        if let Some(name) = head
                            && found(name, Some(postfixes))
                        {
                            return true;
                        }
                        for postfix in postfixes {
                            match statement.postfix(postfix) {
                                Postfix::Call(entries) | Postfix::UnnamedConstructor(entries) => {
                                    work.extend(entries.map(|entry| {
                                        Work::Expression(statement.entry(entry).value)
                                    }));
                                }
                                Postfix::Index(index) => work.push(Work::Expression(index)),
                                Postfix::Field(_)
                                | Postfix::Dereference
                                | Postfix::Pointer
                                | Postfix::Break
                                | Postfix::Error => {}
                            }
                        }
                        if head.is_none() {
                            work.push(Work::Expression(primary));
                        }
                    }
                    Expression::UnnamedConstructor { entries } | Expression::Tuple { entries } => {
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
                        work.extend(body.map(Work::Expression));
                        work.extend(name.map(Work::Bind));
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
                        work.extend(branches.map(Work::Branch));
                        work.push(Work::Expression(scrutinee));
                    }
                    Expression::Loop {
                        name,
                        invariants,
                        body,
                        ..
                    } => {
                        work.push(Work::Leave(hidden.bound.len()));
                        work.push(Work::Expression(body));
                        if let Some(invariants) = invariants {
                            work.push(Work::Binders(invariants, None));
                        }
                        work.push(Work::Bind(name));
                    }
                    Expression::Operation { operands, .. } => {
                        work.extend(operands.map(|(_, operand)| Work::Expression(operand)));
                    }
                    Expression::Number(_)
                    | Expression::Float(_)
                    | Expression::String(_)
                    | Expression::Hole
                    | Expression::Sort
                    | Expression::SelfValue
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
pub fn blocks(statements: &[Statement<'_>]) -> Vec<BlockSource> {
    // Where each name is first defined.
    let mut definitions: HashMap<&str, usize> = HashMap::new();
    for (index, statement) in statements.iter().enumerate() {
        if let Role::Defines(name) = role(*statement) {
            definitions.entry(name).or_insert(index);
        }
    }
    let mut taken = vec![false; statements.len()];
    let mut found = Vec::new();
    for first in 0..statements.len() {
        if taken[first] {
            continue;
        }
        taken[first] = true;
        let mut members = vec![first as u32];
        if let Role::Declares(name) = role(statements[first]) {
            let mut names = HashSet::from([name]);
            let mut end = definitions.get(name).copied().filter(|at| *at > first);
            // The declarations passed over that are not of the cycle so
            // far: one a member mentions or defines is of the cycle too.
            let mut passed: Vec<(&str, usize)> = Vec::new();
            let mut next = first + 1;
            while end.is_some_and(|end| next <= end) {
                let statement = statements[next];
                // A statement is of the cycle where it declares or defines
                // a member, or mentions one.
                let member = match role(statement) {
                    Role::Declares(name) | Role::Defines(name) => names.contains(name),
                    Role::Other => false,
                };
                if taken[next] {
                    next += 1;
                    continue;
                }
                if !(member || mentions(statement, &names)) {
                    if let Role::Declares(name) = role(statement)
                        && !passed.contains(&(name, next))
                    {
                        passed.push((name, next));
                    }
                    next += 1;
                    continue;
                }
                taken[next] = true;
                members.push(next as u32);
                match role(statement) {
                    Role::Declares(name) => {
                        names.insert(name);
                        let defined = definitions.get(name).copied();
                        end = end.max(defined.filter(|at| *at > next));
                    }
                    Role::Defines(name) => {
                        names.insert(name);
                    }
                    Role::Other => {}
                }
                // A declaration passed over that this member defines or
                // mentions joins, and the statements after it are looked
                // at again, since they may mention it.
                let joins = passed.iter().position(|&(name, at)| {
                    at < next
                        && (matches!(role(statement), Role::Defines(defined) if defined == name)
                            || mentions(statement, &HashSet::from([name])))
                });
                match joins {
                    Some(position) => {
                        let (name, at) = passed.swap_remove(position);
                        taken[at] = true;
                        members.push(at as u32);
                        names.insert(name);
                        let defined = definitions.get(name).copied();
                        end = end.max(defined.filter(|defined| *defined > at));
                        // The member itself is looked at again too: it
                        // may mention another declaration passed over.
                        taken[next] = false;
                        members.retain(|member| *member != next as u32);
                        next = at + 1;
                    }
                    None => next += 1,
                }
            }
            members.sort_unstable();
        }
        found.push(BlockSource {
            statements: members,
        });
    }
    found.sort_by_key(|block| block.statements.last().copied());
    found
}

/// A path written in a file whose head is the name of a root: the
/// statement it stands in, the name, and the names of the steps that
/// follow it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathWritten {
    pub statement: u32,
    pub head: Token,
    pub steps: Vec<Token>,
}

/// The paths of a file that start at a root (`language/syntax.md`,
/// Modules and visibility): a name of `roots` at the head of an operand,
/// or alone, that no local of its statement and no statement of the top
/// level before its own hides. O(the nodes of the file).
#[must_use]
pub fn reaches(statements: &[Statement<'_>], roots: &HashSet<&str>) -> Vec<PathWritten> {
    let mut visible = roots.clone();
    let mut paths = Vec::new();
    for (index, statement) in statements.iter().enumerate() {
        if visible.is_empty() {
            break;
        }
        walk(*statement, &visible, &mut |head, postfixes| {
            let steps = postfixes
                .into_iter()
                .flatten()
                .map_while(|postfix| match statement.postfix(postfix) {
                    Postfix::Field(name) => Some(name),
                    _ => None,
                })
                .collect();
            paths.push(PathWritten {
                statement: index as u32,
                head,
                steps,
            });
            false
        });
        for name in written(*statement) {
            visible.remove(statement.token_text(name));
        }
    }
    paths
}

/// The names a statement of the top level writes: the name of a
/// definition or of a declaration, and each name of a pattern on a
/// module. Each is in scope from the statement after, and hides a root
/// from there on.
pub(crate) fn written(statement: Statement<'_>) -> Vec<Token> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. }
        | StatementForm::Declaration { name, .. }
        | StatementForm::External { name, .. } => vec![name],
        StatementForm::Binding { pattern, .. } => {
            let mut names = Vec::new();
            let mut patterns = vec![pattern];
            while let Some(pattern) = patterns.pop() {
                match statement.pattern(pattern) {
                    Pattern::Name(name) => names.push(name),
                    Pattern::Constructor {
                        fields: Some(fields),
                        ..
                    }
                    | Pattern::UnnamedConstructor { fields }
                    | Pattern::Tuple { fields } => {
                        patterns.extend(fields.map(|field| statement.entry(field).value));
                    }
                    Pattern::Alternatives(alternatives) => patterns.extend(alternatives),
                    Pattern::As { pattern, name } => {
                        names.push(name);
                        patterns.push(pattern);
                    }
                    Pattern::Constructor { fields: None, .. } | Pattern::Hole | Pattern::Error => {}
                }
            }
            names
        }
        _ => Vec::new(),
    }
}
