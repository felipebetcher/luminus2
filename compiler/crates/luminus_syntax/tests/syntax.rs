//! The lexer and the parser, through the public interface of the crate.

use std::fmt::Write;
use std::path::Path;

use luminus_structures::Lines;
use luminus_syntax::{
    BinderForm, Children, Expression, Level, Misplaced, Node, NodeKind, Pattern, Postfix,
    Statement, StatementForm, SyntaxErrorKind, SyntaxTree, TokenKind, parse,
};

fn tree(text: &str) -> SyntaxTree {
    parse(text.to_owned()).expect("a short text")
}

/// The tree of a text that has no syntax error.
fn valid(text: &str) -> SyntaxTree {
    let tree = tree(text);
    assert_eq!(tree.errors(), [], "in {text}");
    tree
}

/// The code and the line of each error of a text.
fn errors(text: &str) -> Vec<(u16, u32)> {
    let tree = tree(text);
    let lines = Lines::new(tree.text());
    tree.errors()
        .iter()
        .map(|error| (error.kind.code(), lines.line_column(error.start).line))
        .collect()
}

/// The kinds of the errors of a text.
fn kinds(text: &str) -> Vec<SyntaxErrorKind> {
    tree(text).errors().iter().map(|error| error.kind).collect()
}

/// The statements of a text as the forms read them, one on each line.
fn show(text: &str) -> String {
    let tree = tree(text);
    let mut out = String::new();
    for statement in tree.statements() {
        Printer {
            statement,
            out: &mut out,
        }
        .statement(statement.root());
        out.push('\n');
    }
    out
}

/// Writes a tree through its forms. It nests on the stack, so it is for
/// short texts.
struct Printer<'tree, 'out> {
    statement: Statement<'tree>,
    out: &'out mut String,
}

impl Printer<'_, '_> {
    fn text(&mut self, token: luminus_syntax::Token) {
        self.out.push_str(self.statement.token_text(token));
    }

    fn list(&mut self, open: &str, nodes: Children<'_>, each: fn(&mut Self, Node)) {
        self.out.push_str(open);
        for (index, node) in nodes.enumerate() {
            if index > 0 {
                self.out.push(' ');
            }
            each(self, node);
        }
        self.out.push(')');
    }

    fn statement(&mut self, node: Node) {
        match self.statement.statement(node) {
            StatementForm::Definition {
                attributes,
                public,
                name,
                declared_type,
                value,
            } => {
                if let Some(attributes) = attributes {
                    self.list("(attributes ", attributes, Self::attribute);
                    self.out.push(' ');
                }
                self.out.push_str(if public {
                    "(public-define "
                } else {
                    "(define "
                });
                self.text(name);
                if let Some(declared_type) = declared_type {
                    self.out.push_str(" : ");
                    self.expression(declared_type);
                }
                self.out.push(' ');
                self.expression(value);
                self.out.push(')');
            }
            StatementForm::Declaration {
                public,
                name,
                declared_type,
            } => {
                self.out.push_str(if public {
                    "(public-declare "
                } else {
                    "(declare "
                });
                self.text(name);
                self.out.push(' ');
                self.expression(declared_type);
                self.out.push(')');
            }
            StatementForm::External {
                attributes,
                public,
                name,
                declared_type,
                symbol,
            } => {
                if let Some(attributes) = attributes {
                    self.list("(attributes ", attributes, Self::attribute);
                    self.out.push(' ');
                }
                self.out.push_str(if public {
                    "(public-external "
                } else {
                    "(external "
                });
                self.text(name);
                self.out.push(' ');
                self.expression(declared_type);
                if let Some(symbol) = symbol {
                    self.out.push(' ');
                    self.text(symbol);
                }
                self.out.push(')');
            }
            StatementForm::Binding {
                pattern,
                value,
                exits,
            } => {
                self.out.push_str("(bind ");
                self.pattern(pattern);
                self.out.push(' ');
                self.expression(value);
                if let Some(exits) = exits {
                    self.list(" (else ", exits, Self::branch);
                }
                self.out.push(')');
            }
            StatementForm::Write { name, steps, value } => {
                self.out.push_str("(write ");
                self.text(name);
                for step in steps {
                    self.postfix(step);
                }
                self.out.push(' ');
                self.expression(value);
                self.out.push(')');
            }
            StatementForm::Expression(expression) => self.expression(expression),
            StatementForm::Error => self.out.push_str("<error>"),
        }
    }

    fn attribute(&mut self, node: Node) {
        let attribute = self.statement.attribute(node);
        self.text(attribute.name);
        if !attribute.arguments.is_empty() {
            self.list("(", attribute.arguments, Self::expression);
        }
    }

    fn expression(&mut self, node: Node) {
        match self.statement.expression(node) {
            Expression::Name(token)
            | Expression::Number(token)
            | Expression::Float(token)
            | Expression::String(token) => self.text(token),
            Expression::Hole => self.out.push('_'),
            Expression::Sort => self.out.push_str("Type"),
            Expression::SelfValue => self.out.push_str("self"),
            Expression::SelfType => self.out.push_str("Self"),
            Expression::Constructor { name } => {
                self.out.push('.');
                self.text(name);
            }
            Expression::Marked {
                mark,
                constant,
                operand,
            } => {
                self.out.push('(');
                if let Some(mark) = mark {
                    write!(self.out, "{mark:?} ").unwrap();
                }
                if constant {
                    self.out.push_str("constant ");
                }
                self.expression(operand);
                self.out.push(')');
            }
            Expression::Operand { primary, postfixes } => {
                self.expression(primary);
                for postfix in postfixes {
                    self.postfix(postfix);
                }
            }
            Expression::UnnamedConstructor { entries } => {
                self.list(".(", entries, Self::entry_expression);
            }
            Expression::TupleType { binders } => self.list("(tuple-type ", binders, Self::binder),
            Expression::Tuple { entries } => self.list("(tuple ", entries, Self::entry_expression),
            Expression::List { items } => self.list("(list ", items, Self::expression),
            Expression::Array { item, count } => {
                self.out.push_str("(array ");
                self.expression(item);
                self.out.push(' ');
                self.expression(count);
                self.out.push(')');
            }
            Expression::Block {
                mut items,
                has_value,
            } => {
                self.out.push('{');
                while let Some(item) = items.next() {
                    self.out.push(' ');
                    if has_value && items.is_empty() {
                        self.out.push_str("=> ");
                    }
                    self.statement(item);
                }
                self.out.push_str(" }");
            }
            Expression::Type {
                name,
                parameters,
                constructors,
            } => {
                self.out.push_str("(type");
                if let Some(name) = name {
                    self.out.push(' ');
                    self.text(name);
                }
                if let Some(parameters) = parameters {
                    self.list(" (", parameters, Self::binder);
                }
                for constructor in constructors {
                    self.out.push(' ');
                    self.constructor(constructor);
                }
                self.out.push(')');
            }
            Expression::Function {
                name,
                binders,
                result,
                body,
            } => {
                self.out.push_str("(function");
                if let Some(name) = name {
                    self.out.push(' ');
                    self.text(name);
                }
                self.list(" (", binders, Self::binder);
                if let Some(result) = result {
                    self.out.push_str(" -> ");
                    self.expression(result);
                }
                if let Some(body) = body {
                    self.out.push(' ');
                    self.expression(body);
                }
                self.out.push(')');
            }
            Expression::Lambda { parameters, body } => {
                self.list("(lambda (", parameters, Self::entry_pattern);
                self.out.push(' ');
                self.expression(body);
                self.out.push(')');
            }
            Expression::Match {
                scrutinee,
                branches,
            } => {
                self.out.push_str("(match ");
                self.expression(scrutinee);
                for branch in branches {
                    self.out.push(' ');
                    self.branch(branch);
                }
                self.out.push(')');
            }
            Expression::Loop {
                name,
                invariants,
                unbounded,
                body,
            } => {
                self.out.push_str("(loop ");
                self.text(name);
                if let Some(invariants) = invariants {
                    self.list(" (", invariants, Self::binder);
                }
                if unbounded {
                    self.out.push_str(" unbounded");
                }
                self.out.push(' ');
                self.expression(body);
                self.out.push(')');
            }
            Expression::Operation { level, operands } => {
                self.out.push_str(match level {
                    Level::Product => "(product",
                    Level::Sum => "(sum",
                    Level::Comparison => "(compare",
                });
                for (operator, operand) in operands {
                    self.out.push(' ');
                    if let Some(spelling) = operator.and_then(TokenKind::spelling) {
                        self.out.push_str(spelling);
                        self.out.push(' ');
                    }
                    self.expression(operand);
                }
                self.out.push(')');
            }
            Expression::Error => self.out.push_str("<error>"),
        }
    }

    fn postfix(&mut self, node: Node) {
        match self.statement.postfix(node) {
            Postfix::Call(entries) => self.list("(", entries, Self::entry_expression),
            Postfix::Field(name) => {
                self.out.push('.');
                self.text(name);
            }
            Postfix::Dereference => self.out.push_str(".dereference"),
            Postfix::Pointer => self.out.push_str(".pointer"),
            Postfix::Break => self.out.push_str(".break"),
            Postfix::Index(index) => {
                self.out.push('[');
                self.expression(index);
                self.out.push(']');
            }
            Postfix::UnnamedConstructor(entries) => {
                self.list(".(", entries, Self::entry_expression);
            }
            Postfix::Error => self.out.push_str("<error>"),
        }
    }

    fn entry(&mut self, node: Node, value: fn(&mut Self, Node)) {
        let entry = self.statement.entry(node);
        if entry.public {
            self.out.push_str("public ");
        }
        if let Some(name) = entry.name {
            self.text(name);
            self.out.push('=');
        }
        value(self, entry.value);
    }

    fn entry_expression(&mut self, node: Node) {
        self.entry(node, Self::expression);
    }

    fn entry_pattern(&mut self, node: Node) {
        self.entry(node, Self::pattern);
    }

    fn pattern(&mut self, node: Node) {
        match self.statement.pattern(node) {
            Pattern::Name(name) => self.text(name),
            Pattern::Hole => self.out.push('_'),
            Pattern::Constructor { name, fields } => {
                self.out.push('.');
                self.text(name);
                if let Some(fields) = fields {
                    self.list("(", fields, Self::entry_pattern);
                }
            }
            Pattern::UnnamedConstructor { fields } => self.list(".(", fields, Self::entry_pattern),
            Pattern::Tuple { fields } => self.list("(tuple ", fields, Self::entry_pattern),
            Pattern::Alternatives(patterns) => self.list("(or ", patterns, Self::pattern),
            Pattern::As { pattern, name } => {
                self.out.push_str("(as ");
                self.pattern(pattern);
                self.out.push(' ');
                self.text(name);
                self.out.push(')');
            }
            Pattern::Error => self.out.push_str("<error>"),
        }
    }

    fn binder(&mut self, node: Node) {
        match self.statement.binder(node) {
            BinderForm::Binder {
                name,
                declared_type,
                default,
            } => {
                self.text(name);
                self.out.push(':');
                self.expression(declared_type);
                if let Some(default) = default {
                    self.out.push('=');
                    self.expression(default);
                }
            }
            BinderForm::Given { name, default } => {
                self.text(name);
                if let Some(default) = default {
                    self.out.push('=');
                    self.expression(default);
                }
            }
            BinderForm::Variadic => self.out.push_str("..."),
            BinderForm::Error => self.out.push_str("<error>"),
        }
    }

    fn constructor(&mut self, node: Node) {
        let constructor = self.statement.constructor(node);
        self.out.push('[');
        if constructor.public {
            self.out.push_str("public ");
        }
        match constructor.name {
            Some(name) => self.text(name),
            None => self.out.push_str("unnamed"),
        }
        if let Some(fields) = constructor.fields {
            self.list(" (", fields, Self::binder);
        }
        if let Some(result) = constructor.result {
            self.out.push_str(" : ");
            self.expression(result);
        }
        self.out.push(']');
    }

    fn branch(&mut self, node: Node) {
        let branch = self.statement.branch(node).expect("a branch");
        self.out.push('[');
        self.pattern(branch.pattern);
        self.out.push(' ');
        self.expression(branch.body);
        self.out.push(']');
    }
}

fn shows(text: &str, expected: &str) {
    assert_eq!(tree(text).errors(), [], "in {text}");
    assert_eq!(show(text).trim_end(), expected, "of {text}");
}

#[test]
fn the_statements_of_the_top_level() {
    shows("x = 1;", "(define x 1)");
    shows("public x: u64 = 1;", "(public-define x : u64 1)");
    shows("g: T;", "(declare g T)");
    shows(
        "public g: function (n: Natural) -> Natural;",
        "(public-declare g (function (n:Natural) -> Natural))",
    );
    shows(
        "#[inline, budget(4)] public f = function () { };",
        "(attributes inline budget(4)) (public-define f (lambda () { }))",
    );
    shows(
        "#[cold] public external exit: function (status: i32) -> Exited = \"_exit\";",
        "(attributes cold) (public-external exit (function (status:i32) -> Exited) \"_exit\")",
    );
    shows("external Byte: free Type;", "(external Byte (Free Type))");
    shows(
        "(Pointer, public Access, freeze = pin) = std.memory;",
        "(bind (tuple Pointer public Access freeze=pin) std.memory)",
    );
    shows(
        "external open: function (path: Pointer(Text), ..., mode: u32) -> i32;",
        "(external open (function (path:Pointer(Text) ... mode:u32) -> i32))",
    );
}

#[test]
fn the_statements_of_a_block() {
    shows(
        "f = function () { x = 1; y: u64 = x; mutable y = 2; mutable p.f[i].dereference = y; g(); y };",
        "(define f (lambda () { (bind x 1) (define y : u64 x) (write y 2) \
         (write p.f[i].dereference y) g() => y }))",
    );
    shows(
        "f = function () { .Yes = a < b else { .No { .None } }; .Some(value = x) as whole = o; (a, b = c) = t; };",
        "(define f (lambda () { (bind .Yes (compare a < b) (else [.No { => .None }])) \
         (bind (as .Some(value=x) whole) o) (bind (tuple a b=c) t) }))",
    );
    shows(
        "f = function () { match o { .A | .B(_) { 1 } .(x, y) as p { 2 } z { 3 } } };",
        "(define f (lambda () { => (match o [(or .A .B(_)) { => 1 }] [(as .(x y) p) { => 2 }] [z { => 3 }]) }))",
    );
}

#[test]
fn operands_and_operators() {
    shows(
        "x = a + b * c - d / e % f < g;",
        "(define x (compare (sum a + (product b * c) - (product d / e % f)) < g))",
    );
    shows(
        "x = ghost { 0 < n };",
        "(define x (Ghost { => (compare 0 < n) }))",
    );
    shows(
        "x = constant f(y) + z;",
        "(define x (sum (constant f(y)) + z))",
    );
    shows("x = tracked constant T;", "(define x (Tracked constant T))");
    shows(
        "x = a.b(c, d = e).pointer.dereference[i].(f = 1);",
        "(define x a.b(c d=e).pointer.dereference[i].(f=1))",
    );
    shows(
        "x = Natural.Successor(k);",
        "(define x Natural.Successor(k))",
    );
    shows(
        "x = search.break(.Some(cell));",
        "(define x search.break(.Some(cell)))",
    );
    shows("x = [a, b,];", "(define x (list a b))");
    shows("x = [];", "(define x (list ))");
    shows("x = [0; n];", "(define x (array 0 n))");
    shows(
        "x = (a: u64, b: Equal(a, 1) = _);",
        "(define x (tuple-type a:u64 b:Equal(a 1)=_))",
    );
    shows("x = (a = 1, b);", "(define x (tuple a=1 b))");
    shows("x = (a);", "(define x (tuple a))");
    shows("x = .(a, b);", "(define x .(a b))");
    shows(
        "x = lower + { upper - lower } / 2;",
        "(define x (sum lower + (product { => (sum upper - lower) } / 2)))",
    );
}

#[test]
fn numbers_and_strings() {
    shows("x = a -1;", "(define x (sum a - 1))");
    shows("x = f(-1, a - -2);", "(define x f(-1 (sum a - -2)))");
    shows(
        "x = 1.5 + 6.02e23 + -0.25 + 1e-3;",
        "(define x (sum 1.5 + 6.02e23 + -0.25 + 1e-3))",
    );
    shows("x = 1/2;", "(define x (product 1 / 2))");
    shows(
        r#"x = "a\n\t\\\"\0\x1F é";"#,
        r#"(define x "a\n\t\\\"\0\x1F é")"#,
    );
    // A number right after a dot is no fraction.
    let tree = tree("x = pair.0.1;");
    let statement = tree.statements().next().unwrap();
    let kinds: Vec<_> = (0..tree.token_count())
        .map(|index| statement.token_kind(luminus_syntax::Token::from_index(index)))
        .collect();
    assert_eq!(
        kinds[3..7],
        [
            TokenKind::Dot,
            TokenKind::Number,
            TokenKind::Dot,
            TokenKind::Number
        ]
    );
}

#[test]
fn types_functions_and_loops() {
    shows(
        "Natural = type { public Zero, public Successor(predecessor: Self), };",
        "(define Natural (type [public Zero] [public Successor (predecessor:Self)]))",
    );
    shows(
        "Reach = proposition type R (from: Natural) { Stay: Self(from), Step(k: Natural = _): Self(k) };",
        "(define Reach (Proposition (type R (from:Natural) [Stay : Self(from)] [Step (k:Natural=_) : Self(k)])))",
    );
    shows(
        "Point = type { public (x: u64, y: u64) };",
        "(define Point (type [public unnamed (x:u64 y:u64)]))",
    );
    shows("Unit = type { () };", "(define Unit (type [unnamed ()]))");
    shows("Empty = type { };", "(define Empty (type))");
    shows(
        "f = function name(x: A, y: B = _) -> (got: T, read, held = _) { };",
        "(define f (function name (x:A y:B=_) -> (tuple-type got:T read held=_) { }))",
    );
    shows(
        "f = function (x: A) -> function (y: B) -> C { y };",
        "(define f (function (x:A) -> (function (y:B) -> C { => y })))",
    );
    shows("f = function ();", "(define f (function ()))");
    shows("f = function () { };", "(define f (lambda () { }))");
    shows("f = function go() { };", "(define f (function go () { }))");
    shows(
        "f = function (x, .Some(value = y), held = stamped) { };",
        "(define f (lambda (x .Some(value=y) held=stamped) { }))",
    );
    shows(
        "f = function () { loop search (ok: a <= b) unbounded { search() } };",
        "(define f (lambda () { => (loop search (ok:(compare a <= b)) unbounded { => search() }) }))",
    );
    shows(
        "f = function () { loop rows { rows.break() }; };",
        "(define f (lambda () { (loop rows { => rows.break() }) }))",
    );
}

#[test]
fn the_messages_of_the_grammar() {
    use SyntaxErrorKind as Kind;
    let one = |text: &str, kind: Kind| assert_eq!(kinds(text), [kind], "in {text}");
    one("x = (a + b);", Kind::Grouped);
    one("x = f(a: 1);", Kind::ArgumentByColon);
    one(
        "f = function () { match l { [a, ..rest] { } } };",
        Kind::ListPattern,
    );
    one("f = function () { [a, b] = l; };", Kind::ListPattern);
    one("f = function () { x.f = 1; };", Kind::PathAsPattern);
    one(
        "f = function () { .Some(value = x.f) = o; };",
        Kind::PathAsPattern,
    );
    one(
        "f = function () { mutable x.pointer = 1; };",
        Kind::PointerInWrite,
    );
    one(
        "f = function () { match o as p { } };",
        Kind::AsAfterScrutinee,
    );
    one("f = function () { loop { } };", Kind::LoopWithoutName);
    one(
        "f = function () { loop (i: u64 = 0, sum) unbounded { self(i) } };",
        Kind::LoopWithoutName,
    );
    one(
        "f = function () { loop go -> u64 { } };",
        Kind::LoopWithResult,
    );
    one("f = function () { break; };", Kind::BreakAlone);
    one("T = type { A; B };", Kind::SemicolonAfterConstructor);
    one(
        "T = type { A, (x: u64) };",
        Kind::UnnamedConstructorBesideAnother,
    );
    one("public (a, b) = std.memory;", Kind::PublicBeforePattern);
    one("x = 1 @ 2;", Kind::CharacterStartsNoToken);
    one("x = \"abc;\ny = 1;", Kind::StringNotClosed);
    one(r#"x = "a\q";"#, Kind::UnknownEscape);
    one("mutable x = 1;", Kind::NotAllowedHere(Misplaced::BlockOnly));
    one("f(x);", Kind::NotAllowedHere(Misplaced::BlockOnly));
    one(".Some(x) = o;", Kind::NotAllowedHere(Misplaced::BlockOnly));
    one(
        "f = function () { public x = 1; };",
        Kind::NotAllowedHere(Misplaced::TopLevelOnly),
    );
    one(
        "f = function () { g: T; };",
        Kind::NotAllowedHere(Misplaced::TopLevelOnly),
    );
    one(
        "f = function () { (public a) = m; };",
        Kind::NotAllowedHere(Misplaced::PublicInBlock),
    );
    for text in [
        "x = a < b < c;",
        "x = ();",
        "x = a => b;",
        "x = - 1;",
        "x = a | b;",
        "f = function () { a | b; };",
        "f = function () { x as y; };",
        "x = f(a)(b) {};",
        "x = function f(a) { };",
        "x = function (a: u64, ...) -> u64;",
    ] {
        let found = kinds(text);
        assert!(
            matches!(found[..], [Kind::Unexpected { .. }]),
            "in {text}: {found:?}"
        );
    }
}

#[test]
fn an_error_does_not_hide_the_next() {
    // One error for each cause, and the statements after it are read.
    let text = "\
a = f(x y);
b = 1;
c = function () {
    p = g(1, , 2);
    q = [1 2];
    r = h(;
    s = 3
    t = 4;
    u = 5;
};
d = type { A B, C };
e = ;
f = 2;
";
    assert_eq!(
        errors(text),
        [(1, 1), (1, 4), (1, 5), (1, 6), (1, 8), (1, 11), (1, 12)]
    );
    let shown = show(text);
    let lines: Vec<_> = shown.lines().collect();
    assert_eq!(lines[1], "(define b 1)");
    assert_eq!(lines[5], "(define f 2)");
    assert_eq!(lines.len(), 6);
}

#[test]
fn a_block_left_open_is_one_error() {
    let text = "\
f = function () {
    x = 1;
public g = 2;
external h: T;
#[inline] k = function () { };
";
    assert_eq!(errors(text), [(1, 5)]);
    // With its brace, each statement that stands in the block is its own.
    let closed = format!("{text}}};\n");
    assert_eq!(errors(&closed), [(5, 3), (5, 4), (5, 5)]);
}

#[test]
fn a_stray_bracket_costs_its_statement() {
    assert_eq!(errors("a = 1);\nb = 2;\n"), [(1, 1)]);
    assert_eq!(errors("a = f(x = { y; ) });\nb = 2;\n"), [(1, 1)]);
    assert_eq!(errors("a = function () { f(1, };\nb = 2;\n"), [(1, 1)]);
    assert_eq!(errors("}\nb = 2;\n"), [(1, 1)]);
    assert_eq!(
        errors("a = match x { .A => { 1 } .B { 2 } };\nb = 2;\n"),
        [(1, 1)]
    );
    assert_eq!(errors("a = 1"), [(1, 1)]);
}

#[test]
fn a_place_gives_its_exact_bytes() {
    let text = "// a comment\nx = f( a ,  b );  // another\n";
    let tree = valid(text);
    let statement = tree.statements().next().unwrap();
    let root = statement.root();
    let bytes = statement.node_bytes(root);
    assert_eq!(
        &text[bytes.start as usize..bytes.end as usize],
        "x = f( a ,  b );"
    );
    let StatementForm::Definition { name, value, .. } = statement.statement(root) else {
        panic!("a definition");
    };
    assert_eq!(statement.token_text(name), "x");
    let bytes = statement.node_bytes(value);
    assert_eq!(
        &text[bytes.start as usize..bytes.end as usize],
        "f( a ,  b )"
    );
    // An edit of those bytes keeps every byte around them.
    let mut edited = text.to_owned();
    edited.replace_range(bytes.start as usize..bytes.end as usize, "g(a)");
    assert_eq!(edited, "// a comment\nx = g(a);  // another\n");
}

#[test]
fn a_statement_is_the_same_wherever_it_stands() {
    let statement = "f = function (x: u64) -> u64 { match x { .A { x + 1 } } };";
    let alone = valid(statement);
    let moved = valid(&format!("// before\n\na = 1;\n   {statement} b = 2;"));
    let first = alone.statements().next().unwrap();
    let second = moved.statements().nth(1).unwrap();
    assert_eq!(first.node_count(), second.node_count());
    for index in 0..first.node_count() {
        let node = Node::from_index(index);
        assert_eq!(first.kind(node), second.kind(node));
        assert_eq!(first.first_token(node), second.first_token(node));
        assert_eq!(first.token_count(node), second.token_count(node));
        assert!(first.children(node).eq(second.children(node)));
    }
}

#[test]
fn depth_and_length_are_bounded_by_memory_alone() {
    let depth = 1_000_000;
    let mut text = String::from("x = ");
    for _ in 0..depth {
        text.push_str("f([{ ");
    }
    text.push('1');
    for _ in 0..depth {
        text.push_str(" }])");
    }
    text.push(';');
    let tree = parse(text).unwrap();
    assert_eq!(tree.errors(), []);
    assert_eq!(tree.node_count(), 5 * depth + 2);
    // Left open at that depth, it is still one error.
    let open = parse("x = ".to_owned() + &"f([{ ".repeat(depth)).unwrap();
    assert_eq!(open.errors().len(), 1);

    // Errors at that depth are each found in constant time: every `,` is
    // taken by the innermost list, and every `)` after it is a new error.
    let strays = parse("x = f({ ".to_owned() + &"[".repeat(depth) + &", ) ".repeat(depth)).unwrap();
    assert_eq!(strays.errors().len(), depth + 1);

    let mut text = String::from("f = function () {\n");
    for index in 0..100_000 {
        writeln!(text, "    x{index} = a + b * c - d + e + f(x = {index});").unwrap();
    }
    text.push_str("};\n");
    let tree = parse(text).unwrap();
    assert_eq!(tree.errors(), []);
    let statement = tree.statements().next().unwrap();
    let StatementForm::Definition { value, .. } = statement.statement(statement.root()) else {
        panic!("a definition");
    };
    let Expression::Lambda { body, .. } = statement.expression(value) else {
        panic!("a lambda");
    };
    assert_eq!(statement.children(body).count(), 100_000);
    assert_eq!(statement.kind(body), NodeKind::Block);
}

/// The Luminus files of a directory of the repository, with their texts.
fn files(directory: &str) -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join(directory);
    let mut files: Vec<_> = std::fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "lus"))
        .map(|path| {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (
                format!("{directory}/{name}"),
                std::fs::read_to_string(path).unwrap(),
            )
        })
        .collect();
    files.sort();
    files
}

#[test]
fn the_library_and_the_examples_parse() {
    // A loop written with no name, the form the language had before, is the
    // one error these files have: `scratchpad/foundation/README.md`, to do 1.
    let mut old_loops = Vec::new();
    for (name, text) in files("library").into_iter().chain(files("examples")) {
        let lines = Lines::new(&text);
        let tree = parse(text).unwrap();
        let mut count = 0;
        for error in tree.errors() {
            let line = lines.line_column(error.start).line;
            assert_eq!(
                error.kind,
                SyntaxErrorKind::LoopWithoutName,
                "{name}:{line}"
            );
            count += 1;
        }
        // The statements hold every token, and a file with no error holds
        // no `Error` node.
        let covered: usize = tree
            .statements()
            .map(|statement| statement.token_count(statement.root()))
            .sum();
        assert_eq!(covered, tree.token_count(), "{name}");
        if count > 0 {
            old_loops.push((name, count));
        } else {
            for statement in tree.statements() {
                for index in 0..statement.node_count() {
                    assert_ne!(
                        statement.kind(Node::from_index(index)),
                        NodeKind::Error,
                        "{name}"
                    );
                }
            }
        }
    }
    let expected = [
        ("library/arc.lus", 1),
        ("library/chain.lus", 1),
        ("library/mutex.lus", 1),
        ("library/stream.lus", 4),
        ("library/system.lus", 2),
        ("examples/binary_search.lus", 1),
        ("examples/flag.lus", 1),
        ("examples/halves.lus", 1),
        ("examples/table.lus", 2),
        ("examples/words.lus", 1),
    ];
    let found: Vec<_> = old_loops
        .iter()
        .map(|(name, count)| (name.as_str(), *count))
        .collect();
    assert_eq!(found, expected);
}

#[test]
#[ignore = "a measure, run by hand with --release -- --ignored --nocapture"]
fn how_fast_the_library_parses() {
    let texts: Vec<String> = files("library").into_iter().map(|(_, text)| text).collect();
    let bytes: usize = texts.iter().map(String::len).sum();
    let lines: usize = texts.iter().map(|text| text.lines().count()).sum();
    let start = std::time::Instant::now();
    let rounds = 20;
    let (mut tokens, mut nodes) = (0, 0);
    for _ in 0..rounds {
        (tokens, nodes) = (0, 0);
        for text in &texts {
            let tree = parse(text.clone()).unwrap();
            tokens += tree.token_count();
            nodes += tree.node_count();
        }
    }
    let seconds = start.elapsed().as_secs_f64() / f64::from(rounds);
    println!("{bytes} bytes, {lines} lines, {tokens} tokens, {nodes} nodes in {seconds:.4} s");
    println!(
        "{:.0} MB/s, {:.1} M lines/s",
        bytes as f64 / seconds / 1e6,
        lines as f64 / seconds / 1e6
    );
}
