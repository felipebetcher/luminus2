//! The reductions of an experiment: each replaces a written form by what
//! the text of `language/` says it stands for, written with the forms
//! that remain, so that the compiler must say of the reduced program
//! what it said of the program. A run takes them only where it names
//! them, `rewrite=reduce`; no other run sees them.
//!
//! Each finds its sites from the syntax alone, in O(the nodes of the
//! file), with a map from each node to its parent made once for each
//! statement.

use std::ops::Range;

use luminus_syntax::{
    BinderForm, Expression, Node, NodeKind, Pattern, Postfix, Statement, StatementForm, SyntaxTree,
    TokenKind,
};

use super::rewrites::{Edit, Piece, Site};

fn text(text: &str) -> Piece {
    Piece::Text(text.to_owned())
}

/// The parent of each node of a statement, by its index.
fn parents(statement: Statement<'_>) -> Vec<Option<Node>> {
    let mut parents = vec![None; statement.node_count()];
    for index in 0..statement.node_count() {
        let node = Node::from_index(index);
        for child in statement.children(node) {
            parents[child.index()] = Some(node);
        }
    }
    parents
}

fn nodes(statement: Statement<'_>) -> impl Iterator<Item = Node> {
    (0..statement.node_count()).map(Node::from_index)
}

fn inside(inner: &Range<u32>, outer: &Range<u32>) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// `pattern = e; rest` is `match e { pattern { rest } }`, and with
/// `else { branches }` it is `match e { pattern { rest } branches }`
/// (`language/syntax.md`, Blocks, Patterns in a binding). The rest is
/// the rest of the block, to its `}`; where the block has no value the
/// `match` stands as its last statement. `names` takes the bindings by a
/// name, and otherwise those by any other pattern.
pub fn bindings(tree: &SyntaxTree, exits_wanted: bool, names: bool) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            if statement.kind(node) != NodeKind::Binding {
                continue;
            }
            let Some(block) = parents[node.index()] else {
                continue;
            };
            let Expression::Block { has_value, .. } = statement.expression(block) else {
                continue;
            };
            let StatementForm::Binding {
                pattern,
                value,
                exits,
            } = statement.statement(node)
            else {
                continue;
            };
            if exits.is_some() != exits_wanted {
                continue;
            }
            let named = matches!(statement.pattern(pattern), Pattern::Name(_));
            if named != names {
                continue;
            }
            let bytes = statement.node_bytes(node);
            let closing = statement.node_bytes(block).end - 1;
            let mut pieces = vec![
                text("match "),
                Piece::Source(statement.node_bytes(value)),
                text(" { "),
                Piece::Source(statement.node_bytes(pattern)),
                text(" {"),
                Piece::Source(bytes.end..closing),
                text("} "),
            ];
            if let Some(exits) = exits {
                let branches: Vec<Node> = exits.collect();
                if let (Some(first), Some(last)) = (branches.first(), branches.last()) {
                    pieces.push(Piece::Source(
                        statement.node_bytes(*first).start..statement.node_bytes(*last).end,
                    ));
                    pieces.push(text(" "));
                }
            }
            pieces.push(text(if has_value { "}" } else { "};" }));
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: bytes.start..closing,
                    pieces,
                }],
            });
        }
    }
    sites
}

/// `self` names the innermost `function` around it, and a label after
/// the word names it too (`language/syntax.md`, Definitions, Functions):
/// each `self` in the body of a function is its label, given one where
/// it has none. A site for each function whose body says `self`.
pub fn self_values(tree: &SyntaxTree) -> Vec<Site> {
    labels(tree, NodeKind::SelfValue, "meeting_self")
}

/// `Self` names the `type` around it, and a label after the word names
/// it too (`language/syntax.md`, Definitions, Inductive types).
pub fn self_types(tree: &SyntaxTree) -> Vec<Site> {
    labels(tree, NodeKind::SelfType, "meeting_type")
}

fn labels(tree: &SyntaxTree, kind: NodeKind, prefix: &str) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        // For each function or type that a mention names, its edits.
        let mut owners: Vec<(Node, Vec<Edit>, String)> = Vec::new();
        for node in nodes(statement) {
            if statement.kind(node) != kind {
                continue;
            }
            let bytes = statement.node_bytes(node);
            let mut up = parents[node.index()];
            let mut owner = None;
            while let Some(candidate) = up {
                // The body of a function, and the constructors of a type,
                // are where the name is in scope.
                let (scope, label) =
                    match statement.expression(candidate) {
                        Expression::Function {
                            body: Some(body),
                            name,
                            ..
                        } if kind == NodeKind::SelfValue
                            && statement.kind(candidate) == NodeKind::Function =>
                        {
                            (Some(statement.node_bytes(body)), name)
                        }
                        Expression::Type {
                            name, constructors, ..
                        } if kind == NodeKind::SelfType
                            && statement.kind(candidate) == NodeKind::Type =>
                        {
                            let constructors: Vec<Node> = constructors.collect();
                            let scope = constructors.first().zip(constructors.last()).map(
                                |(first, last)| {
                                    statement.node_bytes(*first).start
                                        ..statement.node_bytes(*last).end
                                },
                            );
                            (scope, name)
                        }
                        _ => (None, None),
                    };
                if let Some(scope) = scope
                    && inside(&bytes, &scope)
                {
                    owner = Some((candidate, label));
                    break;
                }
                up = parents[candidate.index()];
            }
            let Some((owner, label)) = owner else {
                continue;
            };
            let position = owners.iter().position(|(node, ..)| *node == owner);
            let position = position.unwrap_or_else(|| {
                let (name, edits) = match label {
                    Some(label) => (statement.token_text(label).to_owned(), Vec::new()),
                    None => {
                        let name = format!("{prefix}_{}", statement.node_bytes(owner).start);
                        // The word `function` or `type` is the first token
                        // of the node.
                        let after = statement.token_bytes(statement.first_token(owner)).end;
                        let edit = Edit {
                            range: after..after,
                            pieces: vec![Piece::Text(format!(" {name}"))],
                        };
                        (name, vec![edit])
                    }
                };
                owners.push((owner, edits, name));
                owners.len() - 1
            });
            let name = owners[position].2.clone();
            owners[position].1.push(Edit {
                range: bytes,
                pieces: vec![Piece::Text(name)],
            });
        }
        for (_, edits, _) in owners {
            sites.push(Site {
                statement: index,
                more: 0,
                edits,
            });
        }
    }
    sites
}

/// Whether a node's text ends in `}`: a block, a `match`, a `loop`, a
/// `type`, a lambda or a function with a body.
fn ends_in_brace(statement: Statement<'_>, node: Node) -> bool {
    let bytes = statement.node_bytes(node);
    statement.node_text(node).ends_with('}') && bytes.end > bytes.start
}

/// A block with no statement inside an expression only groups
/// (`language/values.md`, Operators, Hoisting): `{ e }` is `e`, where `e`
/// needs no grouping there. A body, a branch, a block under a mark and a
/// result type keep their braces.
pub fn groups(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            let Expression::Block {
                mut items,
                has_value: true,
            } = statement.expression(node)
            else {
                continue;
            };
            if statement.kind(node) != NodeKind::Block {
                continue;
            }
            let (Some(inner), None) = (items.next(), items.next()) else {
                continue;
            };
            let Some(parent) = parents[node.index()] else {
                continue;
            };
            let inner_kind = statement.kind(inner);
            let operation = matches!(
                inner_kind,
                NodeKind::Sum | NodeKind::Product | NodeKind::Comparison
            );
            let first_child = statement.children(parent).next() == Some(node);
            let fits = match statement.kind(parent) {
                NodeKind::Definition
                | NodeKind::Write
                | NodeKind::Entry
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::Index
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Declaration
                | NodeKind::External => true,
                // A binding's value, not its pattern.
                NodeKind::Binding => !first_child,
                // An entry with no name: a bare name there names a field.
                NodeKind::Call | NodeKind::Tuple | NodeKind::UnnamedConstructor => {
                    inner_kind != NodeKind::Name
                }
                // The value of a block, or a statement of it.
                NodeKind::Block => true,
                NodeKind::Match => first_child && !ends_in_brace(statement, inner),
                NodeKind::Sum | NodeKind::Product | NodeKind::Comparison => {
                    !operation && !ends_in_brace(statement, inner)
                }
                _ => false,
            };
            if !fits {
                continue;
            }
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: statement.node_bytes(node),
                    pieces: vec![Piece::Source(statement.node_bytes(inner))],
                }],
            });
        }
    }
    sites
}

/// The rows of a `match` or of an `else`: a `Branch` whose parent is a
/// `match` or a binding.
fn is_row(statement: Statement<'_>, parents: &[Option<Node>], node: Node) -> bool {
    statement.kind(node) == NodeKind::Branch
        && parents[node.index()].is_some_and(|parent| {
            matches!(statement.kind(parent), NodeKind::Match | NodeKind::Binding)
        })
}

/// A row `p | q { body }` is the rows `p { body } q { body }`: rows are
/// tried in order, and `p | q` binds the same names in both
/// (`language/syntax.md`, `match`, Rows).
pub fn alternatives(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            if !is_row(statement, &parents, node) {
                continue;
            }
            let Some(branch) = statement.branch(node) else {
                continue;
            };
            let Pattern::Alternatives(choices) = statement.pattern(branch.pattern) else {
                continue;
            };
            let body = statement.node_bytes(branch.body);
            let mut pieces = Vec::new();
            for choice in choices {
                pieces.push(Piece::Source(statement.node_bytes(choice)));
                pieces.push(text(" "));
                pieces.push(Piece::Source(body.clone()));
                pieces.push(text(" "));
            }
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: statement.node_bytes(node),
                    pieces,
                }],
            });
        }
    }
    sites
}

/// The value of each entry of a pattern, of a constructor, a tuple or a
/// constructor with no name.
fn pattern_entries(statement: Statement<'_>, pattern: Node) -> Vec<Node> {
    let fields = match statement.pattern(pattern) {
        Pattern::Constructor {
            fields: Some(fields),
            ..
        }
        | Pattern::UnnamedConstructor { fields }
        | Pattern::Tuple { fields } => fields,
        _ => return Vec::new(),
    };
    fields.map(|field| statement.entry(field).value).collect()
}

fn takes_apart(statement: Statement<'_>, pattern: Node) -> bool {
    matches!(
        statement.pattern(pattern),
        Pattern::Constructor { .. } | Pattern::UnnamedConstructor { .. } | Pattern::Tuple { .. }
    )
}

/// Where a row's pattern is the only one that takes its constructor:
/// every other row names another constructor.
fn alone(statement: Statement<'_>, rows: &[Node], row: Node) -> bool {
    let name = |node: Node| {
        statement
            .branch(node)
            .and_then(|branch| match statement.pattern(branch.pattern) {
                Pattern::Constructor { name, .. } => Some(statement.token_text(name)),
                _ => None,
            })
    };
    let Some(own) = name(row) else {
        return rows.len() == 1;
    };
    rows.iter()
        .all(|other| *other == row || name(*other).is_some_and(|other| other != own))
}

/// A pattern that takes several levels apart is one level, and a binding
/// by a pattern of the next level on the field it binds to a name: the
/// core sees one level (`language/syntax.md`, `match`, Rows; Blocks,
/// Patterns in a binding). In a binding, and in a row that alone takes
/// its constructor, so that the inner pattern covers what the row did.
pub fn nested(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            // The pattern, and where its bindings go: after the statement,
            // or at the head of the row's body.
            let (pattern, after) = match statement.kind(node) {
                NodeKind::Binding
                    if parents[node.index()]
                        .is_some_and(|parent| statement.kind(parent) == NodeKind::Block) =>
                {
                    let StatementForm::Binding { pattern, exits, .. } = statement.statement(node)
                    else {
                        continue;
                    };
                    if let Some(exits) = exits {
                        let mut rows: Vec<Node> = exits.collect();
                        rows.push(node);
                        let own = match statement.pattern(pattern) {
                            Pattern::Constructor { name, .. } => statement.token_text(name),
                            _ => continue,
                        };
                        let others_differ = rows.iter().filter(|row| **row != node).all(|row| {
                            statement.branch(*row).is_some_and(|branch| {
                                matches!(statement.pattern(branch.pattern),
                                    Pattern::Constructor { name, .. }
                                        if statement.token_text(name) != own)
                            })
                        });
                        if !others_differ {
                            continue;
                        }
                    }
                    (pattern, statement.node_bytes(node).end)
                }
                _ if is_row(statement, &parents, node) => {
                    let Some(branch) = statement.branch(node) else {
                        continue;
                    };
                    let Some(parent) = parents[node.index()] else {
                        continue;
                    };
                    let rows: Vec<Node> = statement
                        .children(parent)
                        .filter(|child| statement.kind(*child) == NodeKind::Branch)
                        .collect();
                    // The binding with `else` whose row this is counts too.
                    if statement.kind(parent) == NodeKind::Binding {
                        continue;
                    }
                    if !alone(statement, &rows, node) {
                        continue;
                    }
                    (branch.pattern, statement.node_bytes(branch.body).start + 1)
                }
                _ => continue,
            };
            if !takes_apart(statement, pattern) {
                continue;
            }
            let mut edits = Vec::new();
            let mut bindings = Vec::new();
            for value in pattern_entries(statement, pattern) {
                if !takes_apart(statement, value) {
                    continue;
                }
                let bytes = statement.node_bytes(value);
                let name = format!("meeting_nested_{}", bytes.start);
                edits.push(Edit {
                    range: bytes.clone(),
                    pieces: vec![Piece::Text(name.clone())],
                });
                bindings.push(text(" "));
                bindings.push(Piece::Source(bytes));
                bindings.push(Piece::Text(format!(" = {name};")));
            }
            if edits.is_empty() {
                continue;
            }
            edits.push(Edit {
                range: after..after,
                pieces: bindings,
            });
            sites.push(Site {
                statement: index,
                more: 0,
                edits,
            });
        }
    }
    sites
}

/// `pattern as name` names the whole value the pattern takes apart
/// (`language/syntax.md`, `match`, `as`): in a binding, `p as n = e;` is
/// `n = e; p = n;`, and in a row of a `match` on a name `s`, `p as n {
/// body }` is `p { n = s; body }`, the name refined there.
pub fn as_patterns(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            let (pattern, after, value) = match statement.kind(node) {
                NodeKind::Binding
                    if parents[node.index()]
                        .is_some_and(|parent| statement.kind(parent) == NodeKind::Block) =>
                {
                    let StatementForm::Binding {
                        pattern,
                        exits: None,
                        ..
                    } = statement.statement(node)
                    else {
                        continue;
                    };
                    (pattern, statement.node_bytes(node).end, None)
                }
                _ if is_row(statement, &parents, node) => {
                    let (Some(branch), Some(parent)) =
                        (statement.branch(node), parents[node.index()])
                    else {
                        continue;
                    };
                    let Expression::Match { scrutinee, .. } = statement.expression(parent) else {
                        continue;
                    };
                    if statement.kind(parent) != NodeKind::Match {
                        continue;
                    }
                    let Expression::Name(scrutinee) = statement.expression(scrutinee) else {
                        continue;
                    };
                    (
                        branch.pattern,
                        statement.node_bytes(branch.body).start + 1,
                        Some(statement.token_text(scrutinee)),
                    )
                }
                _ => continue,
            };
            let Pattern::As {
                pattern: inner,
                name,
            } = statement.pattern(pattern)
            else {
                continue;
            };
            let name = statement.token_text(name);
            let edits = match value {
                None => vec![
                    Edit {
                        range: statement.node_bytes(pattern),
                        pieces: vec![Piece::Text(name.to_owned())],
                    },
                    Edit {
                        range: after..after,
                        pieces: vec![
                            text(" "),
                            Piece::Source(statement.node_bytes(inner)),
                            Piece::Text(format!(" = {name};")),
                        ],
                    },
                ],
                Some(scrutinee) => vec![
                    Edit {
                        range: statement.node_bytes(pattern),
                        pieces: vec![Piece::Source(statement.node_bytes(inner))],
                    },
                    Edit {
                        range: after..after,
                        pieces: vec![Piece::Text(format!(" {name} = {scrutinee};"))],
                    },
                ],
            };
            sites.push(Site {
                statement: index,
                more: 0,
                edits,
            });
        }
    }
    sites
}

/// The patterns of a statement, where a pattern stands: before the `=`
/// of a binding in a block, at the head of a row, a parameter of a
/// lambda, and an entry of one of these.
fn patterns(statement: Statement<'_>, parents: &[Option<Node>]) -> Vec<Node> {
    let mut roots = Vec::new();
    for node in nodes(statement) {
        match statement.kind(node) {
            NodeKind::Binding
                if parents[node.index()]
                    .is_some_and(|parent| statement.kind(parent) == NodeKind::Block) =>
            {
                if let StatementForm::Binding { pattern, .. } = statement.statement(node) {
                    roots.push(pattern);
                }
            }
            NodeKind::Branch if is_row(statement, parents, node) => {
                roots.extend(statement.branch(node).map(|branch| branch.pattern));
            }
            NodeKind::Lambda => {
                if let Expression::Lambda { parameters, .. } = statement.expression(node) {
                    roots.extend(parameters.map(|entry| statement.entry(entry).value));
                }
            }
            _ => {}
        }
    }
    let mut all = Vec::new();
    while let Some(pattern) = roots.pop() {
        all.push(pattern);
        match statement.pattern(pattern) {
            Pattern::Alternatives(choices) => roots.extend(choices),
            Pattern::As { pattern, .. } => roots.push(pattern),
            _ => roots.extend(pattern_entries(statement, pattern)),
        }
    }
    all
}

/// `_` in a pattern binds a field to a name the program cannot write
/// (`language/syntax.md`, `match`, The hypotheses of a branch): it is a
/// name nothing reads. A site for each.
pub fn holes(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for pattern in patterns(statement, &parents) {
            if !matches!(statement.pattern(pattern), Pattern::Hole) {
                continue;
            }
            let bytes = statement.node_bytes(pattern);
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: bytes.clone(),
                    pieces: vec![Piece::Text(format!("meeting_hole_{}", bytes.start))],
                }],
            });
        }
    }
    sites
}

/// A pattern among the parameters of a lambda is a binding by that
/// pattern at the head of its body (`language/syntax.md`, Functions,
/// Lambdas): the parameter is a name, bound so. A site for each lambda
/// with one.
pub fn lambda_patterns(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        for node in nodes(statement) {
            let Expression::Lambda { parameters, body } = statement.expression(node) else {
                continue;
            };
            if statement.kind(node) != NodeKind::Lambda {
                continue;
            }
            let mut edits = Vec::new();
            let mut bindings = Vec::new();
            for entry in parameters {
                let value = statement.entry(entry).value;
                if matches!(
                    statement.pattern(value),
                    Pattern::Name(_) | Pattern::Hole | Pattern::Error
                ) {
                    continue;
                }
                let bytes = statement.node_bytes(value);
                let name = format!("meeting_parameter_{}", bytes.start);
                edits.push(Edit {
                    range: bytes.clone(),
                    pieces: vec![Piece::Text(name.clone())],
                });
                bindings.push(text(" "));
                bindings.push(Piece::Source(bytes));
                bindings.push(Piece::Text(format!(" = {name};")));
            }
            if edits.is_empty() {
                continue;
            }
            let after = statement.node_bytes(body).start + 1;
            edits.push(Edit {
                range: after..after,
                pieces: bindings,
            });
            sites.push(Site {
                statement: index,
                more: 0,
                edits,
            });
        }
    }
    sites
}

/// The names of the loops around a node.
fn loops_around(statement: Statement<'_>, parents: &[Option<Node>], node: Node) -> Vec<String> {
    let mut names = Vec::new();
    let mut up = parents[node.index()];
    while let Some(parent) = up {
        if let Expression::Loop { name, .. } = statement.expression(parent)
            && statement.kind(parent) == NodeKind::Loop
        {
            names.push(statement.token_text(name).to_owned());
        }
        up = parents[parent.index()];
    }
    names
}

/// A statement `e;` discards its value, as a binding by `_` does: a call
/// used as a statement and one bound by a pattern that leaves its fields
/// out put the same in scope (`language/syntax.md`, Blocks, Bindings):
/// `e;` is `_ = e;`. A call of a loop and a `break` end their path as
/// the last statement of a block, and are left.
pub fn statements(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            let Expression::Block { items, has_value } = statement.expression(node) else {
                continue;
            };
            if statement.kind(node) != NodeKind::Block {
                continue;
            }
            let items: Vec<Node> = items.collect();
            let written = if has_value {
                &items[..items.len().saturating_sub(1)]
            } else {
                &items[..]
            };
            for &item in written {
                if !matches!(statement.statement(item), StatementForm::Expression(_)) {
                    continue;
                }
                if let Expression::Operand { primary, postfixes } = statement.expression(item)
                    && statement.kind(item) == NodeKind::Operand
                {
                    let postfixes: Vec<Node> = postfixes.collect();
                    let breaks = postfixes
                        .iter()
                        .any(|postfix| matches!(statement.postfix(*postfix), Postfix::Break));
                    let loops = loops_around(statement, &parents, item);
                    let calls_a_loop = matches!(statement.expression(primary),
                        Expression::Name(name) if loops.iter().any(|loop_name| loop_name == statement.token_text(name)));
                    if breaks || calls_a_loop {
                        continue;
                    }
                }
                let at = statement.node_bytes(item).start;
                sites.push(Site {
                    statement: index,
                    more: 0,
                    edits: vec![Edit {
                        range: at..at,
                        pieces: vec![text("_ = ")],
                    }],
                });
            }
        }
    }
    sites
}

/// Whether a node of a statement is a type as written: the type of a
/// binder, the stated type of a definition or a declaration, or the
/// result of a function.
fn type_positions(statement: Statement<'_>) -> Vec<Node> {
    let mut types = Vec::new();
    for node in nodes(statement) {
        match statement.kind(node) {
            NodeKind::Binder => {
                if let luminus_syntax::BinderForm::Binder { declared_type, .. } =
                    statement.binder(node)
                {
                    types.push(declared_type);
                }
            }
            NodeKind::Definition => {
                if let StatementForm::Definition {
                    declared_type: Some(stated),
                    ..
                } = statement.statement(node)
                {
                    types.push(stated);
                }
            }
            NodeKind::Declaration | NodeKind::External => match statement.statement(node) {
                StatementForm::Declaration { declared_type, .. }
                | StatementForm::External { declared_type, .. } => types.push(declared_type),
                _ => {}
            },
            NodeKind::Function => {
                if let Expression::Function {
                    result: Some(result),
                    ..
                } = statement.expression(node)
                    && statement.kind(result) != NodeKind::Binders
                {
                    types.push(result);
                }
            }
            _ => {}
        }
    }
    types
}

/// The names of the prelude a reduction of an operator calls.
pub const OPERATOR_FUNCTIONS: [&str; 9] = [
    "Less",
    "LessOrEqual",
    "Equal",
    "Not",
    "sum",
    "difference",
    "product",
    "quotient",
    "remainder",
];

/// In a type nothing runs, and an operator there is the call of its
/// operation in place (`language/values.md`, Operators, Hoisting): `a +
/// b` is `sum(a = a, b = b)`, and so `difference`, `product`, `quotient`
/// and `remainder` of the prelude (`language/tokens.md`, Operators). A
/// comparison that is the whole type is its proposition (Operators,
/// Propositions): `a < b` is `Less(a, b)`, `a <= b` `LessOrEqual(a, b)`,
/// `>` and `>=` the same with the operands swapped, `a == b` `Equal(a,
/// b)` and `a != b` `Not(Equal(a, b))`. A site for each operation.
pub fn operators(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let types = type_positions(statement);
        let ranges: Vec<Range<u32>> = types
            .iter()
            .map(|node| statement.node_bytes(*node))
            .collect();
        for node in nodes(statement) {
            let Expression::Operation { level, operands } = statement.expression(node) else {
                continue;
            };
            let bytes = statement.node_bytes(node);
            let operands: Vec<(Option<TokenKind>, Node)> = operands.collect();
            let pieces = match level {
                luminus_syntax::Level::Comparison => {
                    if !types.contains(&node) {
                        continue;
                    }
                    let [(None, left), (Some(operator), right)] = operands[..] else {
                        continue;
                    };
                    let (left, right) = (statement.node_bytes(left), statement.node_bytes(right));
                    let (before, first, second, after) = match operator {
                        TokenKind::Less => ("Less(", left, right, ")"),
                        TokenKind::LessEqual => ("LessOrEqual(", left, right, ")"),
                        TokenKind::Greater => ("Less(", right, left, ")"),
                        TokenKind::GreaterEqual => ("LessOrEqual(", right, left, ")"),
                        TokenKind::EqualEqual => ("Equal(", left, right, ")"),
                        TokenKind::NotEqual => ("Not(Equal(", left, right, "))"),
                        _ => continue,
                    };
                    vec![
                        text(before),
                        Piece::Source(first),
                        text(", "),
                        Piece::Source(second),
                        text(after),
                    ]
                }
                _ => {
                    if !ranges.iter().any(|range| inside(&bytes, range)) {
                        continue;
                    }
                    // Read from the left: the first operand, then each
                    // operation on what came before.
                    let mut pieces = Vec::new();
                    let mut opened = Vec::new();
                    for (operator, _) in operands.iter().skip(1).rev() {
                        let function = match operator {
                            Some(TokenKind::Plus) => "sum",
                            Some(TokenKind::Minus) => "difference",
                            Some(TokenKind::Star) => "product",
                            Some(TokenKind::Slash) => "quotient",
                            Some(TokenKind::Percent) => "remainder",
                            _ => break,
                        };
                        opened.push(function);
                    }
                    if opened.len() + 1 != operands.len() {
                        continue;
                    }
                    for function in &opened {
                        pieces.push(Piece::Text(format!("{function}(a = ")));
                    }
                    pieces.push(Piece::Source(statement.node_bytes(operands[0].1)));
                    for (_, operand) in &operands[1..] {
                        pieces.push(text(", b = "));
                        pieces.push(Piece::Source(statement.node_bytes(*operand)));
                        pieces.push(text(")"));
                    }
                    pieces
                }
            };
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: bytes,
                    pieces,
                }],
            });
        }
    }
    sites
}

/// `p.dereference.x` is `p.x`, and so before an index: a field or index
/// step goes through any number of `Pointer`s (`language/memory.md`,
/// Paths). In an operand and in the path of a write.
pub fn dereferences(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        for node in nodes(statement) {
            let steps: Vec<Node> = match statement.kind(node) {
                NodeKind::Operand => statement.children(node).skip(1).collect(),
                NodeKind::Path => statement.children(node).collect(),
                _ => continue,
            };
            for pair in steps.windows(2) {
                let [step, next] = pair else { continue };
                if !matches!(statement.postfix(*step), Postfix::Dereference) {
                    continue;
                }
                if !matches!(
                    statement.postfix(*next),
                    Postfix::Field(_) | Postfix::Index(_)
                ) {
                    continue;
                }
                sites.push(Site {
                    statement: index,
                    more: 0,
                    edits: vec![Edit {
                        range: statement.node_bytes(*step),
                        pieces: Vec::new(),
                    }],
                });
            }
        }
    }
    sites
}

/// A write to a local with no address, in the block that binds it with
/// its type written, rebinds it for the rest of the block, at the type
/// of the local it hides (`language/syntax.md`, Blocks, Writes): there,
/// `mutable x = e;` is `x: T = e;`. The binding found is the last
/// statement of the block before the write that binds `x`; a local with
/// `.pointer` taken or indexed anywhere in the statement has an address
/// and is left.
pub fn writes(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for node in nodes(statement) {
            let StatementForm::Write { name, steps, value } = statement.statement(node) else {
                continue;
            };
            if statement.kind(node) != NodeKind::Write || !steps.is_empty() {
                continue;
            }
            let name = statement.token_text(name);
            let Some(block) = parents[node.index()] else {
                continue;
            };
            if statement.kind(block) != NodeKind::Block {
                continue;
            }
            let before: Vec<Node> = statement
                .children(block)
                .take_while(|item| *item != node)
                .collect();
            let binds = |item: Node| match statement.statement(item) {
                StatementForm::Definition { name: bound, .. } => {
                    statement.token_text(bound) == name
                }
                StatementForm::Binding { pattern, .. } => {
                    super::rewrites::mentions(statement, &statement.node_bytes(pattern), name)
                }
                _ => false,
            };
            let Some(binding) = before.iter().rev().find(|item| binds(**item)) else {
                continue;
            };
            let StatementForm::Definition {
                declared_type: Some(stated),
                ..
            } = statement.statement(*binding)
            else {
                continue;
            };
            let tokens: Vec<_> = statement.tokens(statement.root()).collect();
            let addressed = tokens.windows(3).any(|three| {
                statement.token_text(three[0]) == name
                    && ((statement.token_kind(three[1]) == TokenKind::Dot
                        && statement.token_kind(three[2]) == TokenKind::Pointer)
                        || statement.token_kind(three[1]) == TokenKind::LeftBracket)
            });
            if addressed {
                continue;
            }
            let bytes = statement.node_bytes(node);
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: bytes.start..statement.node_bytes(value).start,
                    pieces: vec![
                        Piece::Text(format!("{name}: ")),
                        Piece::Source(statement.node_bytes(stated)),
                        text(" = "),
                    ],
                }],
            });
        }
    }
    sites
}

/// What the experiment of tuples as types left as written, by why: each
/// a tuple form the rewrite of `tuples` has no `type` to write for.
pub const TUPLES_LEFT: [&str; 7] = [
    "a result that gives a parameter back",
    "a result with `_` in a field type",
    "a tuple type that names `Self`",
    "a tuple type with a postfix",
    "a pattern on a module",
    "a tuple type that names `self`",
    "a tuple type that names a former of its thread",
];

/// The declared formers of the library whose values are of their thread
/// (`language/concurrency.md`, Masks): a `type` with a field that holds
/// one is LUS4025, and a tuple type is not.
const OF_THEIR_THREAD: [&str; 6] = [
    "Mask",
    "Opened",
    "Blocking",
    "Effects",
    "Frame",
    "Obligations",
];

/// A tuple type `(a: T, b: U)` is a `type` nothing binds with one
/// constructor with no name, `type { (a: T, b: U) }`; a tuple value
/// `(a = x, b = y)` is that constructor, `.(a = x, b = y)`, and so is a
/// tuple pattern (`language/syntax.md`, Tuple types, Inductive types; the
/// question of `scratchpad/specification/map/core-forms.json`). A site
/// for each tuple form, and the count of those left, by `TUPLES_LEFT`.
///
/// A tuple type under a mark is written in a block, `tracked { type {
/// ... } }`, since a mark before `type` is the class of the `type` and
/// not of the binder. Left as written: a result with a bare entry or
/// with `_` in a field type, which the text reads only in a result; a
/// tuple type that names `Self`, which would name the new `type`; one
/// that names `self`, which the constructors of a `type` that nothing
/// binds do not see (the checker's `local::unbound_type`), and a statement
/// that reads one failing so fails with nothing said; one followed by a
/// postfix, which a `type` cannot take; a pattern on a module, which is no
/// value. With `data_only`, a tuple type that names a former of its thread
/// is left too, so that what LUS4025 hides shows.
pub fn tuples(tree: &SyntaxTree, data_only: bool) -> (Vec<Site>, [usize; 7]) {
    let mut sites = Vec::new();
    let mut left = [0; 7];
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        // The patterns on a module: a binding whose value is a path that
        // starts at the library.
        let mut on_modules: Vec<Range<u32>> = Vec::new();
        for node in nodes(statement) {
            if statement.kind(node) != NodeKind::Binding {
                continue;
            }
            let StatementForm::Binding { pattern, value, .. } = statement.statement(node) else {
                continue;
            };
            let top = parents[node.index()].is_none();
            let path = statement.tokens(value).all(|token| {
                matches!(
                    statement.token_kind(token),
                    TokenKind::Name | TokenKind::Dot
                )
            });
            let library = statement.token_text(statement.first_token(value)) == "std";
            if top || (path && library) {
                on_modules.push(statement.node_bytes(pattern));
            }
        }
        let on_module = |bytes: &Range<u32>| on_modules.iter().any(|module| inside(bytes, module));
        let names = |node: Node, kind: TokenKind| {
            statement
                .tokens(node)
                .any(|token| statement.token_kind(token) == kind)
        };
        let dot = |bytes: Range<u32>| Site {
            statement: index,
            more: 0,
            edits: vec![Edit {
                range: bytes.start..bytes.start + 1,
                pieces: vec![text(".(")],
            }],
        };
        for node in nodes(statement) {
            let bytes = statement.node_bytes(node);
            let parent = parents[node.index()];
            let parent_kind = parent.map(|parent| statement.kind(parent));
            match statement.kind(node) {
                NodeKind::Tuple => {
                    if parent_kind == Some(NodeKind::Lambda) {
                        // The parameters of a lambda.
                        continue;
                    }
                    if on_module(&bytes) {
                        left[4] += 1;
                        continue;
                    }
                    // A tuple value, or a pattern.
                    sites.push(dot(bytes));
                }
                NodeKind::Binders => {
                    let Some(parent) = parent else {
                        continue;
                    };
                    let result = match statement.kind(parent) {
                        NodeKind::Function => {
                            if statement.children(parent).next() == Some(node) {
                                continue;
                            }
                            true
                        }
                        NodeKind::Type | NodeKind::ConstructorDeclaration | NodeKind::Loop => {
                            continue;
                        }
                        _ => false,
                    };
                    if result {
                        let mut given = false;
                        let mut hole = false;
                        for binder in statement.children(node) {
                            match statement.binder(binder) {
                                BinderForm::Binder { declared_type, .. } => {
                                    hole |= statement.tokens(declared_type).any(|token| {
                                        statement.token_kind(token) == TokenKind::Underscore
                                    });
                                }
                                _ => given = true,
                            }
                        }
                        if given {
                            left[0] += 1;
                            continue;
                        }
                        if hole {
                            left[1] += 1;
                            continue;
                        }
                    }
                    if names(node, TokenKind::SelfType) {
                        left[2] += 1;
                        continue;
                    }
                    if names(node, TokenKind::SelfValue) {
                        left[5] += 1;
                        continue;
                    }
                    let of_their_thread = statement.tokens(node).any(|token| {
                        statement.token_kind(token) == TokenKind::Name
                            && OF_THEIR_THREAD.contains(&statement.token_text(token))
                    });
                    if data_only && of_their_thread {
                        left[6] += 1;
                        continue;
                    }
                    if statement.kind(parent) == NodeKind::Operand
                        && statement.children(parent).next() == Some(node)
                        && statement.children(parent).nth(1).is_some()
                    {
                        left[3] += 1;
                        continue;
                    }
                    let (open, close) = if statement.kind(parent) == NodeKind::Marked {
                        ("{ type { ", " } }")
                    } else {
                        ("type { ", " }")
                    };
                    sites.push(Site {
                        statement: index,
                        more: 0,
                        edits: vec![Edit {
                            range: bytes.clone(),
                            pieces: vec![text(open), Piece::Source(bytes), text(close)],
                        }],
                    });
                }
                _ => {}
            }
        }
    }
    (sites, left)
}
