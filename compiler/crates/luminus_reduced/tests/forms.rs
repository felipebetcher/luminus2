//! A reduced statement reads, through each form of each node, what its
//! statement of the syntax tree reads, the names as their texts: over
//! every file of the library, of the examples and of the tests.
//!
//! Time: O(the nodes of the files).

use std::fmt::Write;
use std::path::Path;

use luminus_reduced as reduced;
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

/// Each form of a node of the syntax tree, written out.
fn written(statement: syntax::Statement<'_>, node: syntax::Node) -> String {
    use syntax::{BinderForm, Expression, Pattern, Postfix, StatementForm};
    let text = |token: syntax::Token| statement.token_text(token).to_owned();
    let list = |children: syntax::Children<'_>| nodes(children.map(syntax::Node::index));
    let mut out = String::new();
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
            declared_type.map(syntax::Node::index),
            value.index()
        ),
        StatementForm::Declaration {
            public,
            name,
            declared_type,
        } => format!(
            "declaration {public} {} {}",
            text(name),
            declared_type.index()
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
            declared_type.index(),
            symbol.map(text)
        ),
        StatementForm::Binding {
            pattern,
            value,
            exits,
        } => format!(
            "binding {} {} {:?}",
            pattern.index(),
            value.index(),
            exits.map(list)
        ),
        StatementForm::Write { name, steps, value } => {
            format!("write {} {} {}", text(name), list(steps), value.index())
        }
        StatementForm::Expression(value) => format!("expression {}", value.index()),
        StatementForm::Error => "error".to_owned(),
    };
    writeln!(out, "statement {form}").unwrap();
    writeln!(out, "attributes {:?}", statement.attributes(node).map(list)).unwrap();
    let form = match statement.expression(node) {
        Expression::Name(token) => format!("name {}", text(token)),
        Expression::Number(token) => format!("number {}", text(token)),
        Expression::Float(token) => format!("float {}", text(token)),
        Expression::String(token) => format!("string {}", text(token)),
        Expression::Hole => "hole".to_owned(),
        Expression::Sort => "sort".to_owned(),
        Expression::SelfValue => "self".to_owned(),
        Expression::SelfType => "Self".to_owned(),
        Expression::Constructor { name } => format!("constructor {}", text(name)),
        Expression::Marked {
            mark,
            lowest,
            constant,
            operand,
        } => format!("marked {mark:?} {lowest} {constant} {}", operand.index()),
        Expression::Operand { primary, postfixes } => {
            format!("operand {} {}", primary.index(), list(postfixes))
        }
        Expression::UnnamedConstructor { entries } => format!("unnamed {}", list(entries)),
        Expression::TupleType { binders } => format!("tuple type {}", list(binders)),
        Expression::Tuple { entries } => format!("tuple {}", list(entries)),
        Expression::List { items } => format!("list {}", list(items)),
        Expression::Array { item, count } => format!("array {} {}", item.index(), count.index()),
        Expression::Block { items, has_value } => format!("block {} {has_value}", list(items)),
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
        Expression::Function {
            name,
            binders,
            result,
            body,
        } => format!(
            "function {:?} {} {:?} {:?}",
            name.map(text),
            list(binders),
            result.map(syntax::Node::index),
            body.map(syntax::Node::index)
        ),
        Expression::Lambda { parameters, body } => {
            format!("lambda {} {}", list(parameters), body.index())
        }
        Expression::Match {
            scrutinee,
            branches,
        } => format!("match {} {}", scrutinee.index(), list(branches)),
        Expression::Loop {
            name,
            invariants,
            unbounded,
            body,
        } => format!(
            "loop {} {:?} {unbounded} {}",
            text(name),
            invariants.map(list),
            body.index()
        ),
        Expression::Operation { level, operands } => {
            let operands: Vec<String> = operands
                .map(|(operator, operand)| format!("{operator:?} {}", operand.index()))
                .collect();
            format!("operation {level:?} {}", operands.join(", "))
        }
        Expression::Error => "error".to_owned(),
    };
    writeln!(out, "expression {form}").unwrap();
    let form = match statement.postfix(node) {
        Postfix::Call(entries) => format!("call {}", list(entries)),
        Postfix::Field(name) => format!("field {}", text(name)),
        Postfix::Dereference => "dereference".to_owned(),
        Postfix::Pointer => "pointer".to_owned(),
        Postfix::Break => "break".to_owned(),
        Postfix::Index(index) => format!("index {}", index.index()),
        Postfix::UnnamedConstructor(entries) => format!("unnamed {}", list(entries)),
        Postfix::Error => "error".to_owned(),
    };
    writeln!(out, "postfix {form}").unwrap();
    let form = match statement.pattern(node) {
        Pattern::Name(name) => format!("name {}", text(name)),
        Pattern::Hole => "hole".to_owned(),
        Pattern::Constructor { name, fields } => {
            format!("constructor {} {:?}", text(name), fields.map(list))
        }
        Pattern::UnnamedConstructor { fields } => format!("unnamed {}", list(fields)),
        Pattern::Tuple { fields } => format!("tuple {}", list(fields)),
        Pattern::Alternatives(sides) => format!("alternatives {}", list(sides)),
        Pattern::As { pattern, name } => format!("as {} {}", pattern.index(), text(name)),
        Pattern::Error => "error".to_owned(),
    };
    writeln!(out, "pattern {form}").unwrap();
    let entry = statement.entry(node);
    writeln!(
        out,
        "entry {} {:?} {}",
        entry.public,
        entry.name.map(text),
        entry.value.index()
    )
    .unwrap();
    let form = match statement.binder(node) {
        BinderForm::Binder {
            name,
            declared_type,
            default,
        } => format!(
            "binder {} {} {:?}",
            text(name),
            declared_type.index(),
            default.map(syntax::Node::index)
        ),
        BinderForm::Given { name, default } => format!(
            "given {} {:?}",
            text(name),
            default.map(syntax::Node::index)
        ),
        BinderForm::Variadic => "variadic".to_owned(),
        BinderForm::Error => "error".to_owned(),
    };
    writeln!(out, "binder {form}").unwrap();
    if statement.kind(node) == syntax::NodeKind::ConstructorDeclaration {
        let constructor = statement.constructor(node);
        writeln!(
            out,
            "constructor {} {:?} {:?} {:?}",
            constructor.public,
            constructor.name.map(text),
            constructor.fields.map(list),
            constructor.result.map(syntax::Node::index)
        )
        .unwrap();
    }
    if statement.kind(node) == syntax::NodeKind::Attribute {
        let attribute = statement.attribute(node);
        writeln!(
            out,
            "attribute {} {}",
            text(attribute.name),
            list(attribute.arguments)
        )
        .unwrap();
    }
    let branch = statement
        .branch(node)
        .map(|branch| (branch.pattern.index(), branch.body.index()));
    writeln!(out, "branch {branch:?}").unwrap();
    writeln!(out, "children {}", list(statement.children(node))).unwrap();
    writeln!(out, "kind {:?}", statement.kind(node)).unwrap();
    out
}

/// Each form of a reduced node, written out as `written` writes those of
/// the syntax tree.
fn reduced(statement: reduced::Statement<'_>, node: reduced::Node) -> String {
    use reduced::{BinderForm, Expression, Pattern, Postfix, StatementForm};
    let text = |name: reduced::Name| statement.text(name).to_owned();
    let digits = |literal: reduced::Literal| statement.digits(literal).to_owned();
    let list = |children: reduced::Children<'_>| nodes(children.map(reduced::Node::index));
    let mut out = String::new();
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
            declared_type.map(reduced::Node::index),
            value.index()
        ),
        StatementForm::Declaration {
            public,
            name,
            declared_type,
        } => format!(
            "declaration {public} {} {}",
            text(name),
            declared_type.index()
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
            declared_type.index(),
            symbol.map(digits)
        ),
        StatementForm::Binding {
            pattern,
            value,
            exits,
        } => format!(
            "binding {} {} {:?}",
            pattern.index(),
            value.index(),
            exits.map(list)
        ),
        StatementForm::Write { name, steps, value } => {
            format!("write {} {} {}", text(name), list(steps), value.index())
        }
        StatementForm::Expression(value) => format!("expression {}", value.index()),
        StatementForm::Error => "error".to_owned(),
    };
    writeln!(out, "statement {form}").unwrap();
    writeln!(out, "attributes {:?}", statement.attributes(node).map(list)).unwrap();
    let form = match statement.expression(node) {
        Expression::Name(name) => format!("name {}", text(name)),
        Expression::Number(literal) => format!("number {}", digits(literal)),
        Expression::Float(literal) => format!("float {}", digits(literal)),
        Expression::String(literal) => format!("string {}", digits(literal)),
        Expression::Hole => "hole".to_owned(),
        Expression::Sort => "sort".to_owned(),
        Expression::SelfValue => "self".to_owned(),
        Expression::SelfType => "Self".to_owned(),
        Expression::Constructor { name } => format!("constructor {}", text(name)),
        Expression::Marked {
            mark,
            lowest,
            constant,
            operand,
        } => format!("marked {mark:?} {lowest} {constant} {}", operand.index()),
        Expression::Operand { primary, postfixes } => {
            format!("operand {} {}", primary.index(), list(postfixes))
        }
        Expression::UnnamedConstructor { entries } => format!("unnamed {}", list(entries)),
        Expression::TupleType { binders } => format!("tuple type {}", list(binders)),
        Expression::Tuple { entries } => format!("tuple {}", list(entries)),
        Expression::List { items } => format!("list {}", list(items)),
        Expression::Array { item, count } => format!("array {} {}", item.index(), count.index()),
        Expression::Block { items, has_value } => format!("block {} {has_value}", list(items)),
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
        Expression::Function {
            name,
            binders,
            result,
            body,
        } => format!(
            "function {:?} {} {:?} {:?}",
            name.map(text),
            list(binders),
            result.map(reduced::Node::index),
            body.map(reduced::Node::index)
        ),
        Expression::Lambda { parameters, body } => {
            format!("lambda {} {}", list(parameters), body.index())
        }
        Expression::Match {
            scrutinee,
            branches,
        } => format!("match {} {}", scrutinee.index(), list(branches)),
        Expression::Loop {
            name,
            invariants,
            unbounded,
            body,
        } => format!(
            "loop {} {:?} {unbounded} {}",
            text(name),
            invariants.map(list),
            body.index()
        ),
        Expression::Operation { level, operands } => {
            let operands: Vec<String> = operands
                .map(|(operator, operand)| format!("{operator:?} {}", operand.index()))
                .collect();
            format!("operation {level:?} {}", operands.join(", "))
        }
        Expression::Error => "error".to_owned(),
    };
    writeln!(out, "expression {form}").unwrap();
    let form = match statement.postfix(node) {
        Postfix::Call(entries) => format!("call {}", list(entries)),
        Postfix::Field(name) => format!("field {}", text(name)),
        Postfix::Dereference => "dereference".to_owned(),
        Postfix::Pointer => "pointer".to_owned(),
        Postfix::Break => "break".to_owned(),
        Postfix::Index(index) => format!("index {}", index.index()),
        Postfix::UnnamedConstructor(entries) => format!("unnamed {}", list(entries)),
        Postfix::Error => "error".to_owned(),
    };
    writeln!(out, "postfix {form}").unwrap();
    let form = match statement.pattern(node) {
        Pattern::Name(name) => format!("name {}", text(name)),
        Pattern::Hole => "hole".to_owned(),
        Pattern::Constructor { name, fields } => {
            format!("constructor {} {:?}", text(name), fields.map(list))
        }
        Pattern::UnnamedConstructor { fields } => format!("unnamed {}", list(fields)),
        Pattern::Tuple { fields } => format!("tuple {}", list(fields)),
        Pattern::Alternatives(sides) => format!("alternatives {}", list(sides)),
        Pattern::As { pattern, name } => format!("as {} {}", pattern.index(), text(name)),
        Pattern::Error => "error".to_owned(),
    };
    writeln!(out, "pattern {form}").unwrap();
    let entry = statement.entry(node);
    writeln!(
        out,
        "entry {} {:?} {}",
        entry.public,
        entry.name.map(text),
        entry.value.index()
    )
    .unwrap();
    let form = match statement.binder(node) {
        BinderForm::Binder {
            name,
            declared_type,
            default,
        } => format!(
            "binder {} {} {:?}",
            text(name),
            declared_type.index(),
            default.map(reduced::Node::index)
        ),
        BinderForm::Given { name, default } => format!(
            "given {} {:?}",
            text(name),
            default.map(reduced::Node::index)
        ),
        BinderForm::Variadic => "variadic".to_owned(),
        BinderForm::Error => "error".to_owned(),
    };
    writeln!(out, "binder {form}").unwrap();
    if statement.kind(node) == reduced::NodeKind::ConstructorDeclaration {
        let constructor = statement.constructor(node);
        writeln!(
            out,
            "constructor {} {:?} {:?} {:?}",
            constructor.public,
            constructor.name.map(text),
            constructor.fields.map(list),
            constructor.result.map(reduced::Node::index)
        )
        .unwrap();
    }
    if statement.kind(node) == reduced::NodeKind::Attribute {
        let attribute = statement.attribute(node);
        writeln!(
            out,
            "attribute {} {}",
            text(attribute.name),
            list(attribute.arguments)
        )
        .unwrap();
    }
    let branch = statement
        .branch(node)
        .map(|branch| (branch.pattern.index(), branch.body.index()));
    writeln!(out, "branch {branch:?}").unwrap();
    writeln!(out, "children {}", list(statement.children(node))).unwrap();
    writeln!(out, "kind {:?}", statement.kind(node)).unwrap();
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
            assert_eq!(statement.node_count(), reduced_statement.node_count());
            for node in 0..statement.node_count() {
                let syntax_node = syntax::Node::from_index(node);
                let reduced_node = reduced::Node::from_index(node);
                assert_eq!(
                    written(statement, syntax_node),
                    reduced(reduced_statement, reduced_node),
                    "{}: statement {index}, node {node}",
                    path.display()
                );
                let origin = reduced_statement.origin();
                assert_eq!(
                    statement.node_bytes(syntax_node),
                    origin.node_bytes(reduced_node)
                );
            }
        }
    }
}
