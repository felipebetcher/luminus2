//! A reduced statement reads, through the forms of each node, what its
//! statement of the syntax tree reads, the names as their texts: over
//! every file of the library, of the examples and of the tests. Each node
//! is read through the forms its kind is read by, and the nodes it names
//! are written as the written nodes they were made from (their origin).
//!
//! A written node gives one reduced node of the same forms, but for the
//! forms one meaning reduces to, whose reduction is stated here
//! (`expected`): `.(entries)` is a constructor with no name and the
//! `Call` of its entries, in an operand of its own where it stands alone,
//! and after an operand it is a `ConstructorStep` and that `Call`. A
//! number, a float and a string are each a literal of that kind. A
//! function with no body is a function type, with no label. A pattern
//! among the parameters of a lambda, more than a name or `_`, is a
//! parameter of a name nobody wrote, `(1)`, `(2)`, ... in the order of
//! the statement, and at the head of the body the binding of the pattern
//! to that name (`lambdas`). A block of one value and no statement, where
//! it only groups, gives no node: what stands there is its value
//! (`groups`). A statement `e;` of a block is the binding of `e` to `_`,
//! both made from it, but a `loop` and a call or a `break` of a loop
//! around it (`discarded`). A pattern is read as a binder, one that
//! takes the value apart by its head, or the sides of `p | q`, each with
//! the name `as` gives it, which the node of `as` reads with the form of
//! the pattern on its left (`written_pattern`).
//!
//! Time: O(the nodes of the files).

use std::fmt::Write;
use std::path::Path;

use luminus_abstract_syntax as reduced;
use luminus_syntax as syntax;

/// Every Luminus file under a directory of the repository.
fn files(directory: &Path, found: &mut Vec<std::path::PathBuf>) {
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "lus") {
            found.push(path);
        }
    }
}

fn nodes(list: impl Iterator<Item = usize>) -> String {
    let list: Vec<String> = list.map(|index| index.to_string()).collect();
    format!("[{}]", list.join(" "))
}

/// Whether a node of the syntax tree is `.(entries)`.
fn unnamed(statement: syntax::Statement<'_>, node: syntax::Node) -> bool {
    statement.kind(node) == syntax::NodeKind::UnnamedConstructor
}

/// The children of a written node as the reduced node made from it
/// holds them: `.(entries)` after an operand is two nodes, a constructor
/// and the `Call` of its entries.
fn reduced_children(
    statement: syntax::Statement<'_>,
    node: syntax::Node,
    stand: &[usize],
) -> Vec<usize> {
    let standing = |node: syntax::Node| stand[node.index()];
    let operand = statement.kind(node) == syntax::NodeKind::Operand;
    let mut children = Vec::new();
    for child in statement.children(node) {
        children.push(standing(child));
        if operand && unnamed(statement, child) {
            children.push(standing(child));
        }
    }
    children
}

/// The pattern a written node is, written out as the reduced node made
/// from it reads it, with the name `as` gives it: a binder, a pattern
/// that takes the value apart by its head, or the sides of `p | q`. An
/// operand is a constructor and the `Call` of its fields, a bare
/// constructor has no field, and `as` names the pattern on its left.
fn written_pattern(
    statement: syntax::Statement<'_>,
    node: syntax::Node,
    alias: Option<String>,
    stand: &[usize],
) -> String {
    use syntax::{Expression, NodeKind, Pattern};
    let standing = |node: syntax::Node| stand[node.index()];
    let list = |children: syntax::Children<'_>| nodes(children.map(standing));
    let text = |token: syntax::Token| statement.token_text(token).to_owned();
    if statement.kind(node) == NodeKind::Operand {
        let mut children = statement.children(node);
        let (Some(primary), Some(call)) = (children.next(), children.next()) else {
            return "error".to_owned();
        };
        if unnamed(statement, primary) {
            return format!(
                "apart constructor None {} {alias:?}",
                list(statement.children(primary))
            );
        }
        return match (statement.expression(primary), statement.kind(call)) {
            (Expression::Constructor { name }, NodeKind::Call) => format!(
                "apart constructor {:?} {} {alias:?}",
                Some(text(name)),
                list(statement.children(call))
            ),
            _ => "error".to_owned(),
        };
    }
    match statement.pattern(node) {
        Pattern::Name(name) => format!("binder {:?} {alias:?}", Some(text(name))),
        Pattern::Hole => format!("binder None {alias:?}"),
        Pattern::Constructor { name, fields } => format!(
            "apart constructor {:?} {} {alias:?}",
            Some(text(name)),
            fields.map_or_else(|| "[]".to_owned(), list)
        ),
        Pattern::UnnamedConstructor { fields } => {
            format!("apart constructor None {} {alias:?}", list(fields))
        }
        Pattern::Tuple { fields } => format!("apart tuple {} {alias:?}", list(fields)),
        Pattern::Alternatives(sides) => format!("alternatives {} {alias:?}", list(sides)),
        Pattern::As { pattern, name }
            if alias.is_none() && statement.kind(pattern) != NodeKind::As =>
        {
            written_pattern(statement, pattern, Some(text(name)), stand)
        }
        Pattern::As { .. } | Pattern::Error => "error".to_owned(),
    }
}

/// The forms of a node of the syntax tree that its kind is read by,
/// written out as the reduced node made from it reads them.
fn written(statement: syntax::Statement<'_>, node: syntax::Node, stand: &[usize]) -> String {
    let standing = |node: syntax::Node| stand[node.index()];
    use syntax::{BinderForm, Expression, NodeKind, Postfix, StatementForm};
    let text = |token: syntax::Token| statement.token_text(token).to_owned();
    let list = |children: syntax::Children<'_>| nodes(children.map(standing));
    let mut out = String::new();
    let kind = statement.kind(node);
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other kind is read by its expression, whose `match` names each"
    )]
    match kind {
        NodeKind::Definition
        | NodeKind::Declaration
        | NodeKind::External
        | NodeKind::Binding
        | NodeKind::Write => {
            let form = match statement.statement(node) {
                StatementForm::Definition {
                    attributes,
                    public,
                    name,
                    declared_type,
                    value,
                } => format!(
                    "definition {:?} {public} {} {:?} {}",
                    attributes.map(list),
                    text(name),
                    declared_type.map(standing),
                    standing(value)
                ),
                StatementForm::Declaration {
                    public,
                    name,
                    declared_type,
                } => format!(
                    "declaration {public} {} {}",
                    text(name),
                    standing(declared_type)
                ),
                StatementForm::External {
                    attributes,
                    public,
                    name,
                    declared_type,
                    symbol,
                } => format!(
                    "external {:?} {public} {} {} {:?}",
                    attributes.map(list),
                    text(name),
                    standing(declared_type),
                    symbol.map(text)
                ),
                StatementForm::Binding {
                    pattern,
                    value,
                    exits,
                } => format!(
                    "binding {} {} {:?}",
                    standing(pattern),
                    standing(value),
                    exits.map(list)
                ),
                StatementForm::Write { name, steps, value } => {
                    format!("write {} {} {}", text(name), list(steps), standing(value))
                }
                StatementForm::Expression(value) => format!("expression {}", standing(value)),
                StatementForm::Error => "error".to_owned(),
            };
            writeln!(out, "statement {form}").unwrap();
            writeln!(out, "attributes {:?}", statement.attributes(node).map(list)).unwrap();
        }
        NodeKind::Call
        | NodeKind::Field
        | NodeKind::Dereference
        | NodeKind::Pointer
        | NodeKind::Break
        | NodeKind::Index => {
            let form = match statement.postfix(node) {
                Postfix::Call(entries) => format!("call {}", list(entries)),
                Postfix::Field(name) => format!("field {}", text(name)),
                Postfix::Dereference => "dereference".to_owned(),
                Postfix::Pointer => "pointer".to_owned(),
                Postfix::Break => "break".to_owned(),
                Postfix::Index(index) => format!("index {}", standing(index)),
                Postfix::UnnamedConstructor(_) | Postfix::Error => "error".to_owned(),
            };
            writeln!(out, "postfix {form}").unwrap();
        }
        NodeKind::Entry => {
            let entry = statement.entry(node);
            writeln!(
                out,
                "entry {} {:?} {}",
                entry.public,
                entry.name.map(text),
                standing(entry.value)
            )
            .unwrap();
        }
        NodeKind::Binder | NodeKind::Given | NodeKind::Variadic => {
            let form = match statement.binder(node) {
                BinderForm::Binder {
                    name,
                    declared_type,
                    default,
                } => format!(
                    "binder {} {} {:?}",
                    text(name),
                    standing(declared_type),
                    default.map(standing)
                ),
                BinderForm::Given { name, default } => {
                    format!("given {} {:?}", text(name), default.map(standing))
                }
                BinderForm::Variadic => "variadic".to_owned(),
                BinderForm::Error => "error".to_owned(),
            };
            writeln!(out, "binder {form}").unwrap();
        }
        NodeKind::ConstructorDeclaration => {
            let constructor = statement.constructor(node);
            writeln!(
                out,
                "constructor {} {:?} {:?} {:?}",
                constructor.public,
                constructor.name.map(text),
                constructor.fields.map(list),
                constructor.result.map(standing)
            )
            .unwrap();
        }
        NodeKind::Attribute => {
            let attribute = statement.attribute(node);
            writeln!(
                out,
                "attribute {} {}",
                text(attribute.name),
                list(attribute.arguments)
            )
            .unwrap();
        }
        NodeKind::Branch => {
            let branch = statement
                .branch(node)
                .map(|branch| (standing(branch.pattern), standing(branch.body)));
            writeln!(out, "branch {branch:?}").unwrap();
        }
        NodeKind::Error
        | NodeKind::Path
        | NodeKind::Attributes
        | NodeKind::Alternatives
        | NodeKind::As
        | NodeKind::UnnamedConstructor => {}
        _ => {
            let form = match statement.expression(node) {
                Expression::Name(token) => format!("name {}", text(token)),
                Expression::Number(token) => format!("literal Number {}", text(token)),
                Expression::Float(token) => format!("literal Float {}", text(token)),
                Expression::String(token) => format!("literal String {}", text(token)),
                Expression::Hole => "hole".to_owned(),
                Expression::Sort => "sort".to_owned(),
                Expression::SelfValue => "self".to_owned(),
                Expression::SelfType => "Self".to_owned(),
                Expression::Constructor { name } => {
                    format!("constructor {:?}", Some(text(name)))
                }
                Expression::Marked {
                    mark,
                    lowest,
                    constant,
                    operand,
                } => format!("marked {mark:?} {lowest} {constant} {}", standing(operand)),
                Expression::Operand { primary, .. } => {
                    let children = reduced_children(statement, node, stand);
                    format!(
                        "operand {} {}",
                        standing(primary),
                        nodes(children.into_iter().skip(1))
                    )
                }
                Expression::TupleType { binders } => format!("tuple type {}", list(binders)),
                Expression::Tuple { entries } => format!("tuple {}", list(entries)),
                Expression::List { items } => format!("list {}", list(items)),
                Expression::Array { item, count } => {
                    format!("array {} {}", standing(item), standing(count))
                }
                Expression::Block { items, has_value } => {
                    format!("block {} {has_value}", list(items))
                }
                Expression::Type {
                    name,
                    parameters,
                    constructors,
                } => format!(
                    "type {:?} {:?} {}",
                    name.map(text),
                    parameters.map(list),
                    list(constructors)
                ),
                // With no body, a function type.
                Expression::Function {
                    binders,
                    result,
                    body: None,
                    ..
                } => format!("function type {} {:?}", list(binders), result.map(standing)),
                Expression::Function {
                    name,
                    binders,
                    result,
                    body: Some(body),
                } => format!(
                    "function {:?} {} {:?} {}",
                    name.map(text),
                    list(binders),
                    result.map(standing),
                    standing(body)
                ),
                Expression::Lambda { parameters, body } => {
                    format!("lambda {} {}", list(parameters), standing(body))
                }
                Expression::Match {
                    scrutinee,
                    branches,
                } => format!("match {} {}", standing(scrutinee), list(branches)),
                Expression::Loop {
                    name,
                    invariants,
                    unbounded,
                    body,
                } => format!(
                    "loop {} {:?} {unbounded} {}",
                    text(name),
                    invariants.map(list),
                    standing(body)
                ),
                Expression::Operation { level, operands } => {
                    let operands: Vec<String> = operands
                        .map(|(operator, operand)| format!("{operator:?} {}", standing(operand)))
                        .collect();
                    format!("operation {level:?} {}", operands.join(", "))
                }
                Expression::UnnamedConstructor { .. } | Expression::Error => "error".to_owned(),
            };
            writeln!(out, "expression {form}").unwrap();
        }
    }
    let pattern = matches!(
        kind,
        NodeKind::Operand
            | NodeKind::Name
            | NodeKind::Hole
            | NodeKind::Constructor
            | NodeKind::Tuple
            | NodeKind::Alternatives
            | NodeKind::As
    )
    .then(|| written_pattern(statement, node, None, stand));
    if let Some(pattern) = pattern {
        writeln!(out, "pattern {pattern}").unwrap();
    }
    writeln!(
        out,
        "children {}",
        nodes(reduced_children(statement, node, stand).into_iter())
    )
    .unwrap();
    // A number, a float and a string are one kind, a literal; a function
    // with no body is a function type.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other kind gives a node of its own kind: the reductions are those named"
    )]
    let kind = match kind {
        NodeKind::Number | NodeKind::Float | NodeKind::String => "Literal".to_owned(),
        NodeKind::Function
            if matches!(
                statement.expression(node),
                Expression::Function { body: None, .. }
            ) =>
        {
            "FunctionType".to_owned()
        }
        _ => format!("{kind:?}"),
    };
    writeln!(out, "kind {kind}").unwrap();
    out
}

/// The reduced nodes a written node gives, in order, each written out as
/// `reduced` writes one: the reduction of `.(entries)`, and one node of
/// the same forms for any other.
fn expected(
    statement: syntax::Statement<'_>,
    node: syntax::Node,
    in_operand: Option<bool>,
    stand: &[usize],
) -> Vec<String> {
    let standing = |node: syntax::Node| stand[node.index()];
    if !unnamed(statement, node) {
        return vec![written(statement, node, stand)];
    }
    let entries = nodes(statement.children(node).map(standing));
    let at = standing(node);
    let constructor =
        "expression constructor None\npattern error\nchildren []\nkind Constructor\n".to_owned();
    let call = format!("postfix call {entries}\nchildren {entries}\nkind Call\n");
    match in_operand {
        // Alone: an operand of its own.
        None => vec![
            format!(
                "expression operand {at} [{at}]\npattern apart constructor None {entries} None\nchildren [{at} {at}]\nkind Operand\n"
            ),
            constructor,
            call,
        ],
        // The primary of an operand.
        Some(true) => vec![constructor, call],
        // A postfix.
        Some(false) => vec![
            "postfix constructor\nchildren []\nkind ConstructorStep\n".to_owned(),
            call,
        ],
    }
}

/// What stands for each written node in the reduced statement, by its
/// index: itself, or for a block of one value and no statement where it
/// only groups, the value it ends in through the blocks of one value
/// inside it. A group is an entry, an item, an index, a count, a binder's
/// type or default, a statement or the value of a block, a scrutinee or
/// an operand of an operator, but a block whose value is a `type`, marked
/// or not, and a bare name as an entry with no name.
fn groups(statement: syntax::Statement<'_>) -> Vec<usize> {
    use syntax::{Expression, NodeKind};
    let count = statement.node_count();
    let mut parents = vec![None; count];
    for node in (0..count).map(syntax::Node::from_index) {
        for child in statement.children(node) {
            parents[child.index()] = Some(node);
        }
    }
    let value_of = |node: syntax::Node| match statement.expression(node) {
        Expression::Block {
            mut items,
            has_value: true,
        } if statement.kind(node) == NodeKind::Block => match (items.next(), items.next()) {
            (Some(value), None) => Some(value),
            _ => None,
        },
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
    };
    let mut stand: Vec<usize> = (0..count).collect();
    for block in (0..count).map(syntax::Node::from_index) {
        let (Some(mut value), Some(parent)) = (value_of(block), parents[block.index()]) else {
            continue;
        };
        while let Some(inner) = value_of(value) {
            value = inner;
        }
        let under = match statement.expression(value) {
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
        let first = statement.children(parent).next() == Some(block);
        let groups = statement.kind(under) != NodeKind::Type
            && match statement.kind(parent) {
                NodeKind::Entry
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::Index
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Block
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison => true,
                NodeKind::Match => first,
                NodeKind::Call | NodeKind::Tuple | NodeKind::UnnamedConstructor => {
                    statement.kind(value) != NodeKind::Name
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
                | NodeKind::Field
                | NodeKind::Dereference
                | NodeKind::Pointer
                | NodeKind::Break
                | NodeKind::Binders
                | NodeKind::Variadic
                | NodeKind::Type
                | NodeKind::ConstructorDeclaration
                | NodeKind::Function
                | NodeKind::Lambda
                | NodeKind::Branch
                | NodeKind::Loop
                | NodeKind::Alternatives
                | NodeKind::As => false,
            };
        if groups {
            stand[block.index()] = value.index();
        }
    }
    stand
}

/// The statements `e;` of the blocks of a statement that are the binding
/// of `e` to `_`, by their index: each statement of a block that is an
/// expression, but the value of the block, a `loop` and a call or a
/// `break` of a loop whose body holds it across no function or lambda,
/// each read through a block that only groups it (`stand`).
fn discarded(statement: syntax::Statement<'_>, stand: &[usize]) -> Vec<bool> {
    use syntax::{Expression, NodeKind, Postfix, StatementForm};
    let count = statement.node_count();
    let mut loops: Vec<Option<syntax::Node>> = vec![None; count];
    let mut discarded = vec![false; count];
    for node in (0..count).map(syntax::Node::from_index) {
        let body = match statement.expression(node) {
            Expression::Loop { body, .. } if statement.kind(node) == NodeKind::Loop => Some(body),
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
        };
        let crossed = matches!(statement.kind(node), NodeKind::Function | NodeKind::Lambda);
        for child in statement.children(node) {
            loops[child.index()] = match body {
                Some(body) if body == child => Some(node),
                _ if crossed => None,
                _ => loops[node.index()],
            };
        }
    }
    for block in (0..count).map(syntax::Node::from_index) {
        let Expression::Block { items, has_value } = statement.expression(block) else {
            continue;
        };
        if statement.kind(block) != NodeKind::Block {
            continue;
        }
        let items: Vec<syntax::Node> = items.collect();
        let statements = items.len().saturating_sub(usize::from(has_value));
        for &item in &items[..statements] {
            if !matches!(statement.statement(item), StatementForm::Expression(_)) {
                continue;
            }
            let standing = syntax::Node::from_index(stand[item.index()]);
            let kept = match statement.expression(standing) {
                Expression::Loop { .. } => statement.kind(standing) == NodeKind::Loop,
                Expression::Operand { primary, postfixes } => {
                    let postfixes: Vec<Postfix<'_>> = postfixes
                        .map(|postfix| statement.postfix(postfix))
                        .collect();
                    match (statement.expression(primary), &postfixes[..]) {
                        (
                            Expression::Name(name),
                            [Postfix::Call(_)] | [Postfix::Break, Postfix::Call(_)],
                        ) => {
                            let mut around = loops[item.index()];
                            let mut found = false;
                            while let Some(loop_node) = around {
                                if let Expression::Loop { name: named, .. } =
                                    statement.expression(loop_node)
                                    && statement.token_text(named) == statement.token_text(name)
                                {
                                    found = true;
                                    break;
                                }
                                around = loops[loop_node.index()];
                            }
                            found
                        }
                        _ => false,
                    }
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
                | Expression::Type { .. }
                | Expression::Function { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Operation { .. }
                | Expression::Error => false,
            };
            discarded[item.index()] = !kept;
        }
    }
    discarded
}

/// The nodes a statement `e;` gives: the binding of `e` to `_`, its `_`,
/// then the nodes of `e`, where `e` is no block that only groups.
fn discarding(value: Vec<String>, at: usize, standing: usize) -> Vec<String> {
    let mut nodes = vec![
        format!(
            "statement binding {at} {standing} None\nattributes None\nchildren [{at} {standing}]\nkind Binding\n"
        ),
        "expression hole\npattern binder None None\nchildren []\nkind Hole\n".to_owned(),
    ];
    nodes.extend(value);
    nodes
}

/// The patterns among the parameters of the lambdas of a statement, each
/// with the name its parameter is, and the body of each such lambda with
/// its patterns: by the order of the statement.
fn lambdas(statement: syntax::Statement<'_>) -> (Vec<Option<String>>, Vec<Vec<usize>>) {
    let mut names = vec![None; statement.node_count()];
    let mut bodies = vec![Vec::new(); statement.node_count()];
    let mut count = 0;
    for node in (0..statement.node_count()).map(syntax::Node::from_index) {
        let syntax::Expression::Lambda { parameters, body } = statement.expression(node) else {
            continue;
        };
        if statement.kind(node) != syntax::NodeKind::Lambda {
            continue;
        }
        for entry in parameters {
            let value = statement.entry(entry).value;
            if matches!(
                statement.pattern(value),
                syntax::Pattern::Name(_) | syntax::Pattern::Hole | syntax::Pattern::Error
            ) {
                continue;
            }
            count += 1;
            names[value.index()] = Some(format!("({count})"));
            bodies[body.index()].push(value.index());
        }
    }
    (names, bodies)
}

/// The nodes a pattern among the parameters of a lambda gives: the name
/// of its parameter, then in the body the binding, the pattern, and the
/// name again as its value.
fn parameter(pattern: Vec<String>, name: &str, at: usize) -> Vec<String> {
    let name_node = format!(
        "expression name {name}\npattern binder Some({name:?}) None\nchildren []\nkind Name\n"
    );
    let mut nodes = vec![
        name_node.clone(),
        format!(
            "statement binding {at} {at} None\nattributes None\nchildren [{at} {at}]\nkind Binding\n"
        ),
    ];
    nodes.extend(pattern);
    nodes.push(name_node);
    nodes
}

/// A line of a written node whose list starts with the patterns its
/// lambda binds there: `[a b]` with `p` before is `[p a b]`.
fn with_patterns_first(form: &str, before: &[usize]) -> String {
    if before.is_empty() {
        return form.to_owned();
    }
    let first: Vec<String> = before.iter().map(usize::to_string).collect();
    let first = first.join(" ");
    form.lines()
        .map(|line| {
            let line = if line.starts_with("expression block [") || line.starts_with("children [") {
                let open = line.find('[').unwrap();
                let rest = &line[open + 1..];
                let joined = if rest.starts_with(']') {
                    first.clone()
                } else {
                    format!("{first} ")
                };
                format!("{}[{joined}{rest}", &line[..open])
            } else {
                line.to_owned()
            };
            line + "\n"
        })
        .collect()
}

/// The forms of a reduced node that its kind is read by, written out, the
/// nodes it names as the written nodes they were made from.
fn reduced(statement: reduced::Statement<'_>, node: reduced::Node) -> String {
    use reduced::{BinderForm, Expression, NodeKind, Pattern, Postfix, StatementForm};
    let origin = statement.origin();
    let id = |node: reduced::Node| origin.written_node(node).index();
    let text = |name: reduced::Name| statement.text(name).to_owned();
    let digits = |literal: reduced::Literal| statement.digits(literal).to_owned();
    let list = |children: reduced::Children<'_>| nodes(children.map(id));
    let mut out = String::new();
    let kind = statement.kind(node);
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other kind is read by its expression, whose `match` names each"
    )]
    match kind {
        NodeKind::Definition
        | NodeKind::Declaration
        | NodeKind::External
        | NodeKind::Binding
        | NodeKind::Write => {
            let form = match statement.statement(node) {
                StatementForm::Definition {
                    attributes,
                    public,
                    name,
                    declared_type,
                    value,
                } => format!(
                    "definition {:?} {public} {} {:?} {}",
                    attributes.map(list),
                    text(name),
                    declared_type.map(id),
                    id(value)
                ),
                StatementForm::Declaration {
                    public,
                    name,
                    declared_type,
                } => format!("declaration {public} {} {}", text(name), id(declared_type)),
                StatementForm::External {
                    attributes,
                    public,
                    name,
                    declared_type,
                    symbol,
                } => format!(
                    "external {:?} {public} {} {} {:?}",
                    attributes.map(list),
                    text(name),
                    id(declared_type),
                    symbol.map(digits)
                ),
                StatementForm::Binding {
                    pattern,
                    value,
                    exits,
                } => format!(
                    "binding {} {} {:?}",
                    id(pattern),
                    id(value),
                    exits.map(list)
                ),
                StatementForm::Write { name, steps, value } => {
                    format!("write {} {} {}", text(name), list(steps), id(value))
                }
                StatementForm::Expression(value) => format!("expression {}", id(value)),
                StatementForm::Error => "error".to_owned(),
            };
            writeln!(out, "statement {form}").unwrap();
            writeln!(out, "attributes {:?}", statement.attributes(node).map(list)).unwrap();
        }
        NodeKind::Call
        | NodeKind::Field
        | NodeKind::Dereference
        | NodeKind::Pointer
        | NodeKind::Break
        | NodeKind::Index
        | NodeKind::ConstructorStep => {
            let form = match statement.postfix(node) {
                Postfix::Call(entries) => format!("call {}", list(entries)),
                Postfix::Field(name) => format!("field {}", text(name)),
                Postfix::Dereference => "dereference".to_owned(),
                Postfix::Pointer => "pointer".to_owned(),
                Postfix::Break => "break".to_owned(),
                Postfix::Index(index) => format!("index {}", id(index)),
                Postfix::Constructor => "constructor".to_owned(),
                Postfix::Error => "error".to_owned(),
            };
            writeln!(out, "postfix {form}").unwrap();
        }
        NodeKind::Entry => {
            let entry = statement.entry(node);
            writeln!(
                out,
                "entry {} {:?} {}",
                entry.public,
                entry.name.map(text),
                id(entry.value)
            )
            .unwrap();
        }
        NodeKind::Binder | NodeKind::Given | NodeKind::Variadic => {
            let form = match statement.binder(node) {
                BinderForm::Binder {
                    name,
                    declared_type,
                    default,
                } => format!(
                    "binder {} {} {:?}",
                    text(name),
                    id(declared_type),
                    default.map(id)
                ),
                BinderForm::Given { name, default } => {
                    format!("given {} {:?}", text(name), default.map(id))
                }
                BinderForm::Variadic => "variadic".to_owned(),
                BinderForm::Error => "error".to_owned(),
            };
            writeln!(out, "binder {form}").unwrap();
        }
        NodeKind::ConstructorDeclaration => {
            let constructor = statement.constructor(node);
            writeln!(
                out,
                "constructor {} {:?} {:?} {:?}",
                constructor.public,
                constructor.name.map(text),
                constructor.fields.map(list),
                constructor.result.map(id)
            )
            .unwrap();
        }
        NodeKind::Attribute => {
            let attribute = statement.attribute(node);
            writeln!(
                out,
                "attribute {} {}",
                text(attribute.name),
                list(attribute.arguments)
            )
            .unwrap();
        }
        NodeKind::Branch => {
            let branch = statement
                .branch(node)
                .map(|branch| (id(branch.pattern), id(branch.body)));
            writeln!(out, "branch {branch:?}").unwrap();
        }
        NodeKind::Error
        | NodeKind::Path
        | NodeKind::Attributes
        | NodeKind::Alternatives
        | NodeKind::As => {}
        _ => {
            let form = match statement.expression(node) {
                Expression::Name(name) => format!("name {}", text(name)),
                Expression::Literal { kind, literal } => {
                    format!("literal {kind:?} {}", digits(literal))
                }
                Expression::Hole => "hole".to_owned(),
                Expression::Sort => "sort".to_owned(),
                Expression::SelfValue => "self".to_owned(),
                Expression::SelfType => "Self".to_owned(),
                Expression::Constructor { name } => format!("constructor {:?}", name.map(text)),
                Expression::Marked {
                    mark,
                    lowest,
                    constant,
                    operand,
                } => format!("marked {mark:?} {lowest} {constant} {}", id(operand)),
                Expression::Operand { primary, postfixes } => {
                    format!("operand {} {}", id(primary), list(postfixes))
                }
                Expression::TupleType { binders } => format!("tuple type {}", list(binders)),
                Expression::Tuple { entries } => format!("tuple {}", list(entries)),
                Expression::List { items } => format!("list {}", list(items)),
                Expression::Array { item, count } => format!("array {} {}", id(item), id(count)),
                Expression::Block { items, has_value } => {
                    format!("block {} {has_value}", list(items))
                }
                Expression::Type {
                    name,
                    parameters,
                    constructors,
                } => format!(
                    "type {:?} {:?} {}",
                    name.map(text),
                    parameters.map(list),
                    list(constructors)
                ),
                Expression::FunctionType { binders, result } => {
                    format!("function type {} {:?}", list(binders), result.map(id))
                }
                Expression::Function {
                    name,
                    binders,
                    result,
                    body,
                } => format!(
                    "function {:?} {} {:?} {}",
                    name.map(text),
                    list(binders),
                    result.map(id),
                    id(body)
                ),
                Expression::Lambda { parameters, body } => {
                    format!("lambda {} {}", list(parameters), id(body))
                }
                Expression::Match {
                    scrutinee,
                    branches,
                } => format!("match {} {}", id(scrutinee), list(branches)),
                Expression::Loop {
                    name,
                    invariants,
                    unbounded,
                    body,
                } => format!(
                    "loop {} {:?} {unbounded} {}",
                    text(name),
                    invariants.map(list),
                    id(body)
                ),
                Expression::Operation { level, operands } => {
                    let operands: Vec<String> = operands
                        .map(|(operator, operand)| format!("{operator:?} {}", id(operand)))
                        .collect();
                    format!("operation {level:?} {}", operands.join(", "))
                }
                Expression::Error => "error".to_owned(),
            };
            writeln!(out, "expression {form}").unwrap();
        }
    }
    let pattern = match kind {
        NodeKind::Name
        | NodeKind::Hole
        | NodeKind::Constructor
        | NodeKind::Operand
        | NodeKind::Tuple
        | NodeKind::Alternatives
        | NodeKind::As => Some({
            let form = statement.pattern(node);
            let alias = form.alias().map(text);
            match form {
                Pattern::Binder { name, .. } => {
                    format!("binder {:?} {alias:?}", name.map(text))
                }
                Pattern::Apart {
                    head: reduced::Head::Constructor(name),
                    fields,
                    ..
                } => format!(
                    "apart constructor {:?} {} {alias:?}",
                    name.map(text),
                    list(fields)
                ),
                Pattern::Apart {
                    head: reduced::Head::Tuple,
                    fields,
                    ..
                } => format!("apart tuple {} {alias:?}", list(fields)),
                Pattern::Alternatives { sides, .. } => {
                    format!("alternatives {} {alias:?}", list(sides))
                }
                Pattern::Error => "error".to_owned(),
            }
        }),
        NodeKind::Error
        | NodeKind::Definition
        | NodeKind::Declaration
        | NodeKind::External
        | NodeKind::Binding
        | NodeKind::Write
        | NodeKind::Path
        | NodeKind::Attributes
        | NodeKind::Attribute
        | NodeKind::Literal
        | NodeKind::Sort
        | NodeKind::SelfValue
        | NodeKind::SelfType
        | NodeKind::Marked
        | NodeKind::Call
        | NodeKind::Field
        | NodeKind::Dereference
        | NodeKind::Pointer
        | NodeKind::Break
        | NodeKind::Index
        | NodeKind::ConstructorStep
        | NodeKind::Entry
        | NodeKind::Binders
        | NodeKind::Binder
        | NodeKind::Given
        | NodeKind::Variadic
        | NodeKind::List
        | NodeKind::Array
        | NodeKind::Block
        | NodeKind::Type
        | NodeKind::ConstructorDeclaration
        | NodeKind::Function
        | NodeKind::FunctionType
        | NodeKind::Lambda
        | NodeKind::Match
        | NodeKind::Branch
        | NodeKind::Loop
        | NodeKind::Product
        | NodeKind::Sum
        | NodeKind::Comparison => None,
    };
    if let Some(pattern) = pattern {
        writeln!(out, "pattern {pattern}").unwrap();
    }
    writeln!(out, "children {}", list(statement.children(node))).unwrap();
    writeln!(out, "kind {kind:?}").unwrap();
    out
}

#[test]
fn every_node_reads_the_forms_of_its_written_node() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let mut found = Vec::new();
    for directory in ["library", "examples", "tests"] {
        files(&root.join(directory), &mut found);
    }
    found.sort();
    assert!(found.len() > 100, "the files of the repository are found");
    for path in found {
        // A file that is no text is refused before it is parsed.
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        let tree = syntax::parse(text.clone()).unwrap();
        let file = reduced::ReducedFile::parse(text).unwrap();
        assert_eq!(tree.statements().len(), file.statement_count());
        for (index, statement) in tree.statements().enumerate() {
            let reduced_statement = file.statement(index);
            let origin = reduced_statement.origin();
            // The reduced nodes made from each written node, in order.
            let mut made: Vec<Vec<reduced::Node>> = vec![Vec::new(); statement.node_count()];
            for node in (0..reduced_statement.node_count()).map(reduced::Node::from_index) {
                made[origin.written_node(node).index()].push(node);
                assert_eq!(
                    statement.node_bytes(origin.written_node(node)),
                    origin.node_bytes(node)
                );
            }
            // Where each written node stands in an operand: its primary
            // or a postfix.
            let mut in_operand = vec![None; statement.node_count()];
            for node in (0..statement.node_count()).map(syntax::Node::from_index) {
                if statement.kind(node) == syntax::NodeKind::Operand {
                    for (position, child) in statement.children(node).enumerate() {
                        in_operand[child.index()] = Some(position == 0);
                    }
                }
            }
            let (names, bodies) = lambdas(statement);
            let mut stand = groups(statement);
            // A statement `e;` stands as the binding made from it.
            let discarded = discarded(statement, &stand);
            let grouped = stand.clone();
            for (node, discarded) in discarded.iter().enumerate() {
                if *discarded {
                    stand[node] = node;
                }
            }
            for node in (0..statement.node_count()).map(syntax::Node::from_index) {
                let reduced: Vec<String> = made[node.index()]
                    .iter()
                    .map(|&made| reduced(reduced_statement, made))
                    .collect();
                let mut expected = match grouped[node.index()] == node.index() {
                    true => expected(statement, node, in_operand[node.index()], &stand),
                    // A group gives no node.
                    false => Vec::new(),
                };
                if discarded[node.index()] {
                    expected = discarding(expected, node.index(), grouped[node.index()]);
                }
                if let Some(name) = &names[node.index()] {
                    expected = parameter(expected, name, node.index());
                }
                if let Some(first) = expected.first_mut() {
                    *first = with_patterns_first(first, &bodies[node.index()]);
                }
                assert_eq!(
                    expected,
                    reduced,
                    "{}: statement {index}, node {}",
                    path.display(),
                    node.index()
                );
            }
        }
    }
}
