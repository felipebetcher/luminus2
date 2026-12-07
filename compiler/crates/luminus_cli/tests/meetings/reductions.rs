//! The reductions of the test of meetings: each writes a form as what the
//! text of `language/` says it stands for, with the forms that remain, so
//! that the compiler must say of the reduced program what it said of the
//! program. A place where the text gives the written form a rule of its
//! own, or where the reduction would need a form the syntax lacks, is
//! left out, with the sentence of the text that says so.
//!
//! Each finds its sites from the syntax alone, in O(the nodes of the
//! file), with a map from each node to its parent made once for each
//! statement; the bindings take a pass more over a statement for each
//! local it binds to a module.

use std::ops::Range;

use luminus_syntax::{
    Expression, Mark, Node, NodeKind, Pattern, Postfix, Statement, StatementForm, SyntaxTree,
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

/// Whether a value is a path that may end in a module: a name of
/// `modules`, then fields only.
fn module_path(statement: Statement<'_>, value: Node, modules: &[String]) -> bool {
    let (head, steps) = match statement.expression(value) {
        Expression::Name(name) => (name, true),
        Expression::Operand { primary, postfixes } => {
            let Expression::Name(name) = statement.expression(primary) else {
                return false;
            };
            let fields = postfixes
                .into_iter()
                .all(|postfix| matches!(statement.postfix(postfix), Postfix::Field(_)));
            (name, fields)
        }
        Expression::Number(_)
        | Expression::Float(_)
        | Expression::String(_)
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::UnnamedConstructor { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => return false,
    };
    steps
        && modules
            .iter()
            .any(|module| module == statement.token_text(head))
}

/// The names that may stand for a module in a file: the roots of the
/// run, and each name a definition of the top level binds to a path from
/// one of them, in the order of the file.
fn modules(tree: &SyntaxTree, roots: &[&str]) -> Vec<String> {
    let mut modules: Vec<String> = roots.iter().map(|root| (*root).to_owned()).collect();
    for statement in tree.statements() {
        if let StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } = statement.statement(statement.root())
            && module_path(statement, value, &modules)
        {
            modules.push(statement.token_text(name).to_owned());
        }
    }
    modules
}

/// Whether a binding by a name is one the text gives a rule of its own,
/// by its value.
fn named_by_its_own_rule(statement: Statement<'_>, value: Node) -> bool {
    let form = match statement.expression(value) {
        Expression::Marked { operand, mark, .. } => (operand, mark),
        Expression::Name(_)
        | Expression::Number(_)
        | Expression::Float(_)
        | Expression::String(_)
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Operand { .. }
        | Expression::UnnamedConstructor { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => (value, None),
    };
    match statement.expression(form.0) {
        // "A local function that runs, that a block binds by name, may
        // have them. It is a definition at the top level, made where the
        // block binds it" (`language/values.md`, Constants and keys).
        Expression::Function { body: Some(_), .. } => {
            !matches!(form.1, Some(Mark::Ghost | Mark::Tracked))
        }
        // "A `type` that is not the whole value of a top-level
        // definition, one bound in a block [...] is a former over the
        // names in scope it mentions [...]. The binding, and `Self`
        // inside, are the former at those names" (`language/syntax.md`,
        // Inductive types, A `type` inside another value).
        Expression::Type { .. } => true,
        // "Where the call is the whole value of a binding by name,
        // `buffer = alloca(T = u8, count = n);`, the local is that name.
        // Anywhere else the local has no name" (`language/library.md`,
        // `alloca`).
        // The callee is a name or a path of a module to one.
        Expression::Operand { primary, postfixes } => {
            let Expression::Name(mut last) = statement.expression(primary) else {
                return false;
            };
            let postfixes: Vec<Node> = postfixes.into_iter().collect();
            let Some((call, path)) = postfixes.split_last() else {
                return false;
            };
            for step in path {
                let Postfix::Field(field) = statement.postfix(*step) else {
                    return false;
                };
                last = field;
            }
            matches!(statement.postfix(*call), Postfix::Call(_))
                && statement.token_text(last) == "alloca"
        }
        Expression::Name(_)
        | Expression::Number(_)
        | Expression::Float(_)
        | Expression::String(_)
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::UnnamedConstructor { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Function { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => false,
    }
}

/// `pattern = e; rest` is `match e { pattern { rest } }`, and with
/// `else { branches }` it is `match e { pattern { rest } branches }`
/// (`language/syntax.md`, Blocks, Patterns in a binding). The rest is
/// the rest of the block, to its `}`, its end included: the `match` is the
/// last expression of the block, with no `;`, so where the block has no
/// value a branch with none makes the value the block's end made, where
/// the names the pattern binds are in scope. `names` takes the bindings by
/// a name, and otherwise those by any other pattern.
///
/// Left out: a value that may be a module, since "a module has no type
/// that can be written, so it stands only where none is asked: the right
/// side of a definition or a pattern binding, and the head of a path"
/// (`language/syntax.md`, Modules and visibility, A module is a value),
/// where a scrutinee is LUS1010; a path that ends in a value of a module
/// is left out with it. And a binding by a name that the text gives a
/// rule of its own (`named_by_its_own_rule`).
///
/// Left out too: a binding in the scope of a binder whose cell the end
/// of the block ends (`ends_a_cell_around`). "The cell ends once on each
/// path, at the end of its scope: at the `}`" (`language/memory.md`, A
/// local with an address), and the rest of the binding runs to that `}`,
/// "its end included": the cell ends where what the rest bound is in
/// scope, its hypotheses among them. The `match` written is the last
/// expression of the block, so its `}` comes after the `match`, past the
/// meeting of its ends, where nothing the branch bound is in scope: a
/// token the branch moved to an address it proves the same as the cell's
/// is not found at the cell's end.
pub(super) fn bindings(
    tree: &SyntaxTree,
    roots: &[&str],
    exits_wanted: bool,
    names: bool,
) -> Vec<Site> {
    let mut sites = Vec::new();
    let file_modules = modules(tree, roots);
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        // A local bound to a module is one too, wherever it is read in
        // the statement.
        let mut modules = file_modules.clone();
        loop {
            let found: Vec<String> = nodes(statement)
                .filter_map(|node| match statement.statement(node) {
                    StatementForm::Binding { pattern, value, .. }
                        if statement.kind(node) == NodeKind::Binding =>
                    {
                        match statement.pattern(pattern) {
                            Pattern::Name(name)
                                if module_path(statement, value, &modules)
                                    && !modules
                                        .iter()
                                        .any(|module| module == statement.token_text(name)) =>
                            {
                                Some(statement.token_text(name).to_owned())
                            }
                            Pattern::Name(_)
                            | Pattern::Hole
                            | Pattern::Constructor { .. }
                            | Pattern::UnnamedConstructor { .. }
                            | Pattern::Tuple { .. }
                            | Pattern::Alternatives(_)
                            | Pattern::As { .. }
                            | Pattern::Error => None,
                        }
                    }
                    StatementForm::Definition { .. }
                    | StatementForm::Declaration { .. }
                    | StatementForm::External { .. }
                    | StatementForm::Binding { .. }
                    | StatementForm::Write { .. }
                    | StatementForm::Expression(_)
                    | StatementForm::Error => None,
                })
                .collect();
            if found.is_empty() {
                break;
            }
            modules.extend(found);
        }
        for node in nodes(statement) {
            if statement.kind(node) != NodeKind::Binding {
                continue;
            }
            let Some(block) = parents[node.index()] else {
                continue;
            };
            let Expression::Block { .. } = statement.expression(block) else {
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
            if named != names
                || module_path(statement, value, &modules)
                || (named && named_by_its_own_rule(statement, value))
                || ends_a_cell_around(statement, &parents, block, node)
            {
                continue;
            }
            let bytes = statement.node_bytes(node);
            let closing = statement.node_bytes(block).end - 1;
            // A function type with no body would take the rows for its
            // body: it is written in a block.
            let operand = match statement.expression(value) {
                Expression::Marked { operand, .. } => operand,
                Expression::Name(_)
                | Expression::Number(_)
                | Expression::Float(_)
                | Expression::String(_)
                | Expression::Hole
                | Expression::Sort
                | Expression::SelfValue
                | Expression::SelfType
                | Expression::Constructor { .. }
                | Expression::Operand { .. }
                | Expression::UnnamedConstructor { .. }
                | Expression::TupleType { .. }
                | Expression::Tuple { .. }
                | Expression::List { .. }
                | Expression::Array { .. }
                | Expression::Block { .. }
                | Expression::Type { .. }
                | Expression::Function { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => value,
            };
            let header = matches!(
                statement.expression(operand),
                Expression::Function { body: None, .. }
            );
            let (open, close) = if header { ("{ ", " }") } else { ("", "") };
            let mut pieces = vec![
                text("match "),
                text(open),
                Piece::Source(statement.node_bytes(value)),
                text(close),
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
            pieces.push(text("}"));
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

/// Whether a name has a cell in the frame: "a binder has a cell in the
/// frame where, in its scope, `.pointer` of it or of a field of it is
/// taken, or it is indexed" (`language/memory.md`, A local with an
/// address). Read off the tokens of the whole statement, which may take
/// in a name the binder hides. O(the tokens of the statement).
fn has_a_cell(statement: Statement<'_>, name: &str) -> bool {
    let tokens: Vec<_> = statement.tokens(statement.root()).collect();
    let kind = |at: usize| tokens.get(at).map(|&token| statement.token_kind(token));
    (0..tokens.len()).any(|start| {
        if kind(start) != Some(TokenKind::Name) || statement.token_text(tokens[start]) != name {
            return false;
        }
        let mut at = start + 1;
        loop {
            match (kind(at), kind(at + 1)) {
                (Some(TokenKind::LeftBracket), _) => return true,
                (Some(TokenKind::Dot), Some(TokenKind::Pointer)) => return true,
                (Some(TokenKind::Dot), Some(TokenKind::Name)) => at += 2,
                _ => return false,
            }
        }
    })
}

/// Whether the end of `block` ends the cell of a binder whose scope holds
/// `item`: a local the block binds before it, or a binder of the function
/// or lambda whose body the block is (`language/memory.md`, A local with
/// an address). O(the items before it and the tokens of the statement for
/// each name).
fn ends_a_cell_around(
    statement: Statement<'_>,
    parents: &[Option<Node>],
    block: Node,
    item: Node,
) -> bool {
    let mut scopes: Vec<Range<u32>> = statement
        .children(block)
        .take_while(|before| *before != item)
        .filter_map(|before| match statement.statement(before) {
            StatementForm::Definition { name, .. } => Some(statement.token_bytes(name)),
            StatementForm::Binding { pattern, .. } => Some(statement.node_bytes(pattern)),
            StatementForm::Declaration { .. }
            | StatementForm::External { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        })
        .collect();
    let binders = parents[block.index()].and_then(|owner| match statement.expression(owner) {
        Expression::Function {
            binders,
            body: Some(body),
            ..
        } if body == block => Some(binders),
        Expression::Lambda { parameters, body } if body == block => Some(parameters),
        Expression::Name(_)
        | Expression::Number(_)
        | Expression::Float(_)
        | Expression::String(_)
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::UnnamedConstructor { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    });
    scopes.extend(
        binders
            .into_iter()
            .flatten()
            .map(|binder| statement.node_bytes(binder)),
    );
    statement.tokens(statement.root()).any(|token| {
        let bytes = statement.token_bytes(token);
        statement.token_kind(token) == TokenKind::Name
            && scopes.iter().any(|scope| inside(&bytes, scope))
            && has_a_cell(statement, statement.token_text(token))
    })
}

/// `self` names the innermost `function` around it, and a label after
/// the word names it too (`language/syntax.md`, Definitions, Functions):
/// each `self` in the body of a function is its label, given one where
/// it has none. A site for each function whose body says `self`.
pub(super) fn self_values(tree: &SyntaxTree) -> Vec<Site> {
    labels(tree, NodeKind::SelfValue, "meeting_self")
}

/// `Self` names the `type` around it, and a label after the word names
/// it too (`language/syntax.md`, Definitions, Inductive types).
pub(super) fn self_types(tree: &SyntaxTree) -> Vec<Site> {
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
                        Expression::Name(_)
                        | Expression::Number(_)
                        | Expression::Float(_)
                        | Expression::String(_)
                        | Expression::Hole
                        | Expression::Sort
                        | Expression::SelfValue
                        | Expression::SelfType
                        | Expression::Constructor { .. }
                        | Expression::Marked { .. }
                        | Expression::Operand { .. }
                        | Expression::UnnamedConstructor { .. }
                        | Expression::TupleType { .. }
                        | Expression::Tuple { .. }
                        | Expression::List { .. }
                        | Expression::Array { .. }
                        | Expression::Block { .. }
                        | Expression::Type { .. }
                        | Expression::Function { .. }
                        | Expression::Lambda { .. }
                        | Expression::Match { .. }
                        | Expression::Loop { .. }
                        | Expression::Operation { .. }
                        | Expression::Error => (None, None),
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
pub(super) fn alternatives(tree: &SyntaxTree) -> Vec<Site> {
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
        Pattern::Name(_)
        | Pattern::Hole
        | Pattern::Constructor { .. }
        | Pattern::Alternatives(_)
        | Pattern::As { .. }
        | Pattern::Error => return Vec::new(),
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
                Pattern::Name(_)
                | Pattern::Hole
                | Pattern::UnnamedConstructor { .. }
                | Pattern::Tuple { .. }
                | Pattern::Alternatives(_)
                | Pattern::As { .. }
                | Pattern::Error => None,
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
pub(super) fn nested(tree: &SyntaxTree) -> Vec<Site> {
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
                            Pattern::Name(_)
                            | Pattern::Hole
                            | Pattern::UnnamedConstructor { .. }
                            | Pattern::Tuple { .. }
                            | Pattern::Alternatives(_)
                            | Pattern::As { .. }
                            | Pattern::Error => continue,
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
                NodeKind::Error
                | NodeKind::Definition
                | NodeKind::Declaration
                | NodeKind::External
                | NodeKind::Binding
                | NodeKind::Write
                | NodeKind::Path
                | NodeKind::Attributes
                | NodeKind::Attribute
                | NodeKind::Name
                | NodeKind::Number
                | NodeKind::Float
                | NodeKind::String
                | NodeKind::Hole
                | NodeKind::Sort
                | NodeKind::SelfValue
                | NodeKind::SelfType
                | NodeKind::Constructor
                | NodeKind::Marked
                | NodeKind::Operand
                | NodeKind::Call
                | NodeKind::Field
                | NodeKind::Dereference
                | NodeKind::Pointer
                | NodeKind::Break
                | NodeKind::Index
                | NodeKind::UnnamedConstructor
                | NodeKind::Entry
                | NodeKind::Binders
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Variadic
                | NodeKind::Tuple
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::Block
                | NodeKind::Type
                | NodeKind::ConstructorDeclaration
                | NodeKind::Function
                | NodeKind::Lambda
                | NodeKind::Match
                | NodeKind::Branch
                | NodeKind::Loop
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison
                | NodeKind::Alternatives
                | NodeKind::As => continue,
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
pub(super) fn as_patterns(tree: &SyntaxTree) -> Vec<Site> {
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
                NodeKind::Error
                | NodeKind::Definition
                | NodeKind::Declaration
                | NodeKind::External
                | NodeKind::Binding
                | NodeKind::Write
                | NodeKind::Path
                | NodeKind::Attributes
                | NodeKind::Attribute
                | NodeKind::Name
                | NodeKind::Number
                | NodeKind::Float
                | NodeKind::String
                | NodeKind::Hole
                | NodeKind::Sort
                | NodeKind::SelfValue
                | NodeKind::SelfType
                | NodeKind::Constructor
                | NodeKind::Marked
                | NodeKind::Operand
                | NodeKind::Call
                | NodeKind::Field
                | NodeKind::Dereference
                | NodeKind::Pointer
                | NodeKind::Break
                | NodeKind::Index
                | NodeKind::UnnamedConstructor
                | NodeKind::Entry
                | NodeKind::Binders
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Variadic
                | NodeKind::Tuple
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::Block
                | NodeKind::Type
                | NodeKind::ConstructorDeclaration
                | NodeKind::Function
                | NodeKind::Lambda
                | NodeKind::Match
                | NodeKind::Branch
                | NodeKind::Loop
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison
                | NodeKind::Alternatives
                | NodeKind::As => continue,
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
/// lambda, and an entry of one of these; each with whether it stands in
/// a side of `p | q`.
fn patterns(statement: Statement<'_>, parents: &[Option<Node>]) -> Vec<(Node, bool)> {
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
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Number
            | NodeKind::Float
            | NodeKind::String
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::UnnamedConstructor
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => {}
        }
    }
    let mut roots: Vec<(Node, bool)> = roots.into_iter().map(|root| (root, false)).collect();
    let mut all = Vec::new();
    while let Some((pattern, side)) = roots.pop() {
        all.push((pattern, side));
        match statement.pattern(pattern) {
            Pattern::Alternatives(choices) => roots.extend(choices.map(|choice| (choice, true))),
            Pattern::As { pattern, .. } => roots.push((pattern, side)),
            Pattern::Name(_)
            | Pattern::Hole
            | Pattern::Constructor { .. }
            | Pattern::UnnamedConstructor { .. }
            | Pattern::Tuple { .. }
            | Pattern::Error => roots.extend(
                pattern_entries(statement, pattern)
                    .into_iter()
                    .map(|entry| (entry, side)),
            ),
        }
    }
    all
}

/// `_` in a pattern binds a field to a name the program cannot write
/// (`language/syntax.md`, `match`, The hypotheses of a branch): it is a
/// name nothing reads. A site for each.
///
/// Left out: a `_` in a side of `p | q`, since "`p | q` binds the same
/// names at the same types in both (LUS2056)" (`language/syntax.md`,
/// `match`, Rows): a name the program writes for it is a name the other
/// side does not bind, and the syntax has no name the program cannot
/// write.
pub(super) fn holes(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let parents = parents(statement);
        for (pattern, side) in patterns(statement, &parents) {
            if side || !matches!(statement.pattern(pattern), Pattern::Hole) {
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

/// `p.dereference.x` is `p.x`, and so before an index: a field or index
/// step goes through any number of `Pointer`s (`language/memory.md`,
/// Paths). In an operand and in the path of a write.
pub(super) fn dereferences(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        for node in nodes(statement) {
            let steps: Vec<Node> = match statement.kind(node) {
                NodeKind::Operand => statement.children(node).skip(1).collect(),
                NodeKind::Path => statement.children(node).collect(),
                NodeKind::Error
                | NodeKind::Definition
                | NodeKind::Declaration
                | NodeKind::External
                | NodeKind::Binding
                | NodeKind::Write
                | NodeKind::Attributes
                | NodeKind::Attribute
                | NodeKind::Name
                | NodeKind::Number
                | NodeKind::Float
                | NodeKind::String
                | NodeKind::Hole
                | NodeKind::Sort
                | NodeKind::SelfValue
                | NodeKind::SelfType
                | NodeKind::Constructor
                | NodeKind::Marked
                | NodeKind::Call
                | NodeKind::Field
                | NodeKind::Dereference
                | NodeKind::Pointer
                | NodeKind::Break
                | NodeKind::Index
                | NodeKind::UnnamedConstructor
                | NodeKind::Entry
                | NodeKind::Binders
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Variadic
                | NodeKind::Tuple
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::Block
                | NodeKind::Type
                | NodeKind::ConstructorDeclaration
                | NodeKind::Function
                | NodeKind::Lambda
                | NodeKind::Match
                | NodeKind::Branch
                | NodeKind::Loop
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison
                | NodeKind::Alternatives
                | NodeKind::As => continue,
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
/// an address (`has_a_cell`) is left.
pub(super) fn writes(tree: &SyntaxTree) -> Vec<Site> {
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
                StatementForm::Declaration { .. }
                | StatementForm::External { .. }
                | StatementForm::Write { .. }
                | StatementForm::Expression(_)
                | StatementForm::Error => false,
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
            if has_a_cell(statement, name) {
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
