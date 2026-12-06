//! The nodes of one top-level statement, as the checker reads them, and
//! how they are made from the syntax tree.
//!
//! The nodes of a statement lie in one array in preorder: a node, then
//! the nodes of its first child, then those of the next. A node holds
//! where its subtree ends, so its children are walked by going from one
//! to the end of its subtree, with no pointer and no list on the side.
//! Beside each node, in arrays of their own: its kind, the bits of its
//! form (whether it is `public`, whether it is named, its mark, ...), and
//! one field, which is the name or the literal it writes, or where the
//! operators of an operation start. A name and a literal are each an
//! index into the table of the texts of the statement, and a text is the
//! range of its bytes in the text of the file; the operators of the
//! statement are a table of their own. So a form is read from a node in
//! O(1), and reads no token.
//!
//! Where each node was written is its origin, a table beside the nodes
//! (`origin.rs`), which only what reports reads.
//!
//! A statement is made from its node of the syntax tree whole, once, when
//! it is first asked for: a walk of the tree in preorder, with a stack of
//! what is left to make in place of a recursion, each written node read
//! through the form of its kind. A written node gives one node, but a
//! written form merged into another gives the nodes of that form, each
//! with it as its origin (`unnamed_constructor`, `lambda`, `discarded`,
//! the crate's `CLAUDE.md`), and a block that only groups gives none:
//! its value stands there (`grouped`). A node made is closed, its subtree
//! ended, once what it holds is made. A node of the tree whose form does
//! not fit its kind, which no tree holds outside an `Error`, is an
//! `Error` node here.
//!
//! Whether nothing in an expression runs where it stands
//! (`Statement::runs_nothing`) is asked at each call of an entry that
//! may nest as deep as the statement, so it is answered once for each
//! node as the statement is made: a pass from the last node to the
//! first, which meets the children of a node before it, reads each
//! node's form and its children's answers, an attribute made from the
//! bottom up as Knuth's synthesized attributes are ("Semantics of
//! context-free languages", 1968).
//!
//! A name nobody wrote, as the one a lambda gives a parameter it takes
//! apart by a pattern, is a text of its own: its bytes are those of the
//! written node it stands for, its origin, and what it reads is a word no
//! program can write, `(1)`, `(2)`, ..., one for each in the statement.
//! It has two letters no name has, so no name written is close to it.
//!
//! Time: O(the nodes and the texts of the statement) to make it, and for
//! each statement `e;` that calls a name the loops around it; O(1) to
//! read a node, a child, a field, a text or whether it runs nothing.
//! Space: 15 bytes a node (kind 1, bits 1, runs nothing 1, end 4, field
//! 4, origin 4), 8 a text, 1 an operator, a word
//! for each name nobody wrote, and while it is made the parent and the
//! loop around each written node, the stack of what is left, its depth
//! and the children of the nodes on it.
//!
//! tidy(tests_variant Expression): the crate of the reduced form, which reads its own forms as it
//! makes them
//! tidy(tests_variant Postfix): the crate of the reduced form, which reads its own forms as it
//! makes them
//! tidy(tests_variant StatementForm): the crate of the reduced form, which reads its own forms as
//! it makes them
//! tidy(tests_variant Pattern): the crate of the reduced form, which reads its own forms as it
//! makes them

use crate::form::LiteralKind;
use luminus_structures::{Id, Map};
use luminus_syntax as syntax;

use crate::statement::Statement;

/// Whether a word is one this crate made for a name nobody wrote: no
/// name a program writes starts with `(`. What a message says of such a
/// name is `_`, as of a binder with no name, so no program meets it.
#[must_use]
pub fn unwritten(word: &str) -> bool {
    word.starts_with('(')
}

/// What a `Node` indexes.
pub struct NodeOfStatement;

/// What a `Text` indexes.
pub struct TextOfStatement;

/// The n-th node of its top-level statement, in preorder.
pub type Node = Id<NodeOfStatement>;

/// A text of a statement: a name or a literal. A place in the statement
/// is a node or a text.
pub type Text = Id<TextOfStatement>;

/// A name a form writes: of a binder, a field, a constructor, a label, an
/// entry or a definition. Read by `Statement::text`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Name(pub(crate) Text);

/// A number, a float or a string as written. Read by `Statement::digits`,
/// `Statement::number` and `Statement::bytes`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Literal(pub(crate) Text);

impl Name {
    /// The text the name is, as a place names it.
    #[must_use]
    pub fn text(self) -> Text {
        self.0
    }
}

impl Literal {
    /// The text the literal is, as a place names it.
    #[must_use]
    pub fn text(self) -> Text {
        self.0
    }
}

/// What a node is. The children of each kind are listed in order; a part
/// in brackets is there where its form says so.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum NodeKind {
    /// What holds a syntax error. Its children are what was read.
    Error,
    /// `name = value;` or `name: type = value;`. [`Attributes`], [the
    /// type], the value.
    Definition,
    /// `name: type;`. [`Attributes`], the type.
    Declaration,
    /// `external name: type = "symbol";`. [`Attributes`], the type.
    External,
    /// `pattern = value;`, with `else { branches }` or without. The
    /// pattern, the value, the branches.
    Binding,
    /// `mutable path = value;`. The `Path`, the value.
    Write,
    /// The name a write starts with and its steps. `Field`, `Dereference`
    /// and `Index` nodes.
    Path,
    /// `#[...]`. `Attribute` nodes.
    Attributes,
    /// `name` or `name(arguments)`. The arguments, entries as a call's.
    Attribute,
    Name,
    /// A number, a float or a string, its kind in its bits.
    Literal,
    /// `_`.
    Hole,
    /// `Type`.
    Sort,
    /// `self`.
    SelfValue,
    /// `Self`.
    SelfType,
    /// A constructor, `.Name`, or the one with no name, made of `.(`: its
    /// entries are the `Call` after it, in an `Operand`, which `.(`
    /// always has.
    Constructor,
    /// A mark, `constant`, or both, before an operand. The operand.
    Marked,
    /// A primary and the postfixes after it. The primary, then `Call`,
    /// `Field`, `Dereference`, `Pointer`, `Break`, `Index` and
    /// `ConstructorStep` nodes.
    Operand,
    /// `(entries)` after an operand. The entries.
    Call,
    /// `.name` after an operand.
    Field,
    /// `.dereference`.
    Dereference,
    /// `.pointer`.
    Pointer,
    /// `.break`.
    Break,
    /// `[index]` after an operand. The index.
    Index,
    /// `.(` after an operand: the constructor with no name of the type on
    /// its left, whose entries are the `Call` after it. A constructor
    /// named after an operand is a `Field`, which only the checker tells
    /// from a field.
    ConstructorStep,
    /// An entry of a list written `public`, `name =`, or both. The value.
    /// An entry with neither is its value, with no node around it.
    Entry,
    /// `(binders)`: a tuple type, the parameters of a function, a type, a
    /// constructor or a loop, or the fields of a result. `Binder` nodes;
    /// in a result also `Given` nodes; in an `external` also one `Variadic`.
    Binders,
    /// `name: type` or `name: type = default`. The type, [the default].
    Binder,
    /// `name` or `name = default` in a result. [The default].
    Given,
    /// `...`.
    Variadic,
    /// `(entries)`: a tuple value, a tuple pattern, or the parameters of a
    /// lambda. The entries.
    Tuple,
    /// `[items]`. The items.
    List,
    /// `[item; count]`. The item, the count.
    Array,
    /// `{ statements value }`. The statements, [the value].
    Block,
    /// `type name(parameters) { constructors }`. [`Binders`], then
    /// `ConstructorDeclaration` nodes.
    Type,
    /// `public Name(fields): result`. [`Binders`], [the result].
    ConstructorDeclaration,
    /// `function name(binders) -> result { body }`. `Binders`, [the
    /// result], the `Block`.
    Function,
    /// `function (binders) -> result`, with no body. `Binders`, [the
    /// result].
    FunctionType,
    /// `function (parameters) { body }`. The `Tuple`, the `Block`.
    Lambda,
    /// `match scrutinee { branches }`. The scrutinee, then `Branch` nodes.
    Match,
    /// `pattern { body }`. The pattern, the `Block`.
    Branch,
    /// `loop name(invariants) unbounded { body }`. [`Binders`], the `Block`.
    Loop,
    /// Operands joined by `*`, `/` and `%`. The operands, two or more.
    Product,
    /// Operands joined by `+` and `-`.
    Sum,
    /// Two operands joined by a comparison.
    Comparison,
    /// Patterns joined by `|`.
    Alternatives,
    /// `pattern as name`. The pattern.
    As,
}

/// An operator between two operands of an operation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Operator {
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `*`.
    Star,
    /// `/`.
    Slash,
    /// `%`.
    Percent,
    /// `<`.
    Less,
    /// `<=`.
    LessEqual,
    /// `>`.
    Greater,
    /// `>=`.
    GreaterEqual,
    /// `==`.
    EqualEqual,
    /// `!=`.
    NotEqual,
}

impl Operator {
    fn of(kind: syntax::TokenKind) -> Option<Self> {
        use syntax::TokenKind;
        Some(match kind {
            TokenKind::Plus => Self::Plus,
            TokenKind::Minus => Self::Minus,
            TokenKind::Star => Self::Star,
            TokenKind::Slash => Self::Slash,
            TokenKind::Percent => Self::Percent,
            TokenKind::Less => Self::Less,
            TokenKind::LessEqual => Self::LessEqual,
            TokenKind::Greater => Self::Greater,
            TokenKind::GreaterEqual => Self::GreaterEqual,
            TokenKind::EqualEqual => Self::EqualEqual,
            TokenKind::NotEqual => Self::NotEqual,
            TokenKind::LeftParenthesis
            | TokenKind::RightParenthesis
            | TokenKind::LeftBrace
            | TokenKind::RightBrace
            | TokenKind::LeftBracket
            | TokenKind::RightBracket
            | TokenKind::Comma
            | TokenKind::Colon
            | TokenKind::Semicolon
            | TokenKind::Dot
            | TokenKind::Ellipsis
            | TokenKind::Equal
            | TokenKind::Arrow
            | TokenKind::FatArrow
            | TokenKind::Bar
            | TokenKind::Hash
            | TokenKind::Underscore
            | TokenKind::Sort
            | TokenKind::Type
            | TokenKind::Function
            | TokenKind::Match
            | TokenKind::As
            | TokenKind::Else
            | TokenKind::Loop
            | TokenKind::Break
            | TokenKind::Unbounded
            | TokenKind::Public
            | TokenKind::External
            | TokenKind::SelfValue
            | TokenKind::SelfType
            | TokenKind::Constant
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Name
            | TokenKind::Number
            | TokenKind::Float
            | TokenKind::String
            | TokenKind::UnclosedString
            | TokenKind::Unknown
            | TokenKind::End => return None,
        })
    }
}

/// The bits of the form of a node. What a bit says depends on the kind.
pub(crate) mod bit {
    // tidy(constant): the bits of the form of a reduced node
    pub(crate) const PUBLIC: u8 = 1;
    pub(crate) const NAMED: u8 = 2;
    /// A declared type, or a list of parameters or fields.
    pub(crate) const TYPED: u8 = 4;
    pub(crate) const PARAMETERS: u8 = 4;
    /// Attributes, a result, or `constant`.
    pub(crate) const ATTRIBUTES: u8 = 8;
    pub(crate) const RESULT: u8 = 8;
    pub(crate) const CONSTANT: u8 = 8;
    /// A C symbol, or the branches after `else`.
    pub(crate) const SYMBOL: u8 = 16;
    pub(crate) const EXITS: u8 = 16;
    pub(crate) const UNBOUNDED: u8 = 32;
    /// The last child of a block is its value.
    pub(crate) const VALUE: u8 = 1;
    /// The bits of a `Marked` that hold its mark, zero for none.
    pub(crate) const MARK: u8 = 7;
    /// The bits of a `Literal` that hold its kind: a number, a float or a
    /// string.
    pub(crate) const LITERAL: u8 = 3;
    /// A `Marked` written `lowest`, before a mark and `Type`.
    pub(crate) const LOWEST: u8 = 16;
}

/// The nodes of one top-level statement, with their texts and operators,
/// and their origin.
pub(crate) struct Nodes {
    pub(crate) kinds: Vec<NodeKind>,
    pub(crate) bits: Vec<u8>,
    /// The end of the subtree of each node.
    pub(crate) ends: Vec<u32>,
    /// The field of each node: the word of its name or literal, zero for
    /// none; for an operation, where its operators start.
    pub(crate) fields: Vec<u32>,
    /// The bytes of each text in the text of the file, from and to.
    pub(crate) texts: Vec<(u32, u32)>,
    pub(crate) operators: Vec<Operator>,
    /// The origin of each node: the node of its statement in the syntax
    /// tree it was made from.
    pub(crate) written: Vec<syntax::Node>,
    /// What each name nobody wrote reads, by its text.
    pub(crate) made_names: Map<Text, Box<str>>,
    /// Whether nothing in each node runs where it stands, where it is an
    /// expression (`Statement::runs_nothing`).
    pub(crate) runs_nothing: Vec<bool>,
}

/// The making of the nodes of one statement.
struct Reduction<'tree> {
    statement: syntax::Statement<'tree>,
    nodes: Nodes,
    /// The text made for each token that is one, by the token.
    texts_of_tokens: Map<syntax::Token, Text>,
    /// Where each written node stands in an operand, by its index.
    in_operand: Vec<InOperand>,
    /// The parent of each written node, by its index.
    parents: Vec<Option<syntax::Node>>,
    /// The nodes made from the written node in work that hold what is
    /// made after it, to close once its children are made.
    opened: Vec<usize>,
    /// What is left to make, the next last.
    tasks: Vec<Task>,
    /// Each pattern among the parameters of a lambda, with the name
    /// nobody wrote that the parameter is.
    parameters: Map<syntax::Node, Text>,
    /// Each body of a lambda with such a pattern, with its patterns.
    bodies: Map<syntax::Node, Vec<syntax::Node>>,
    /// The loop whose body holds each written node, by its index, none
    /// across the body of a function or a lambda: what a call of a loop
    /// as a statement may name (`discarded`).
    loops: Vec<Option<syntax::Node>>,
}

/// What is left to make.
#[derive(Clone, Copy)]
enum Task {
    /// The nodes of a written node, then of its children; `pattern` where
    /// it is a pattern of a lambda made in its body, not its parameter.
    Visit { node: syntax::Node, pattern: bool },
    /// The end of the subtree of a node made: the next node made.
    Close(usize),
    /// The binding of a pattern of a lambda to its parameter, at the
    /// head of the body.
    Binding(syntax::Node),
    /// The value of that binding: the name of the parameter.
    Parameter(syntax::Node),
    /// A statement `e;` that discards its value: the binding of `e` to
    /// `_` (`discarded`).
    Discarded(syntax::Node),
}

/// Where a written node stands in the operand around it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum InOperand {
    No,
    /// Its primary.
    Primary,
    /// A postfix after the primary.
    Postfix,
}

impl Nodes {
    /// The nodes of a statement of the syntax tree, whose file's text is
    /// `text`. O(its nodes and its texts).
    pub(crate) fn reduce(statement: syntax::Statement<'_>, text: &str) -> Self {
        let count = statement.node_count();
        let mut reduction = Reduction {
            statement,
            nodes: Self {
                kinds: Vec::with_capacity(count),
                bits: Vec::with_capacity(count),
                ends: Vec::with_capacity(count),
                fields: Vec::with_capacity(count),
                texts: Vec::new(),
                operators: Vec::new(),
                written: Vec::with_capacity(count),
                made_names: Map::default(),
                runs_nothing: Vec::new(),
            },
            texts_of_tokens: Map::default(),
            in_operand: vec![InOperand::No; count],
            parents: vec![None; count],
            opened: Vec::new(),
            tasks: Vec::new(),
            parameters: Map::default(),
            bodies: Map::default(),
            loops: vec![None; count],
        };
        // A parent comes before its children in preorder, so the loop
        // around a parent is known before its children are read.
        for node in (0..count).map(syntax::Node::from_index) {
            let around = match statement.expression(node) {
                syntax::Expression::Loop { body, .. }
                    if statement.kind(node) == syntax::NodeKind::Loop =>
                {
                    Some((body, Some(node)))
                }
                syntax::Expression::Name(_)
                | syntax::Expression::Number(_)
                | syntax::Expression::Float(_)
                | syntax::Expression::String(_)
                | syntax::Expression::Hole
                | syntax::Expression::Sort
                | syntax::Expression::SelfValue
                | syntax::Expression::SelfType
                | syntax::Expression::Constructor { .. }
                | syntax::Expression::Marked { .. }
                | syntax::Expression::Operand { .. }
                | syntax::Expression::UnnamedConstructor { .. }
                | syntax::Expression::TupleType { .. }
                | syntax::Expression::Tuple { .. }
                | syntax::Expression::List { .. }
                | syntax::Expression::Array { .. }
                | syntax::Expression::Block { .. }
                | syntax::Expression::Type { .. }
                | syntax::Expression::Function { .. }
                | syntax::Expression::Lambda { .. }
                | syntax::Expression::Match { .. }
                | syntax::Expression::Loop { .. }
                | syntax::Expression::Operation { .. }
                | syntax::Expression::Error => None,
            };
            let crossed = matches!(
                statement.kind(node),
                syntax::NodeKind::Function | syntax::NodeKind::Lambda
            );
            for child in statement.children(node) {
                reduction.parents[child.index()] = Some(node);
                reduction.loops[child.index()] = match around {
                    Some((body, of)) if body == child => of,
                    _ if crossed => None,
                    _ => reduction.loops[node.index()],
                };
            }
            if statement.kind(node) == syntax::NodeKind::Operand {
                for (position, child) in statement.children(node).enumerate() {
                    reduction.in_operand[child.index()] = match position {
                        0 => InOperand::Primary,
                        _ => InOperand::Postfix,
                    };
                }
            }
        }
        if count > 0 {
            reduction.tasks.push(Task::Visit {
                node: statement.root(),
                pattern: false,
            });
        }
        while let Some(task) = reduction.tasks.pop() {
            match task {
                Task::Visit { node, pattern } => reduction.visit(node, pattern),
                Task::Close(index) => {
                    reduction.nodes.ends[index] = reduction.nodes.kinds.len() as u32;
                }
                Task::Binding(pattern) => {
                    let binding = reduction.push(NodeKind::Binding, pattern, false);
                    reduction.tasks.push(Task::Close(binding));
                    reduction.tasks.push(Task::Parameter(pattern));
                    reduction.tasks.push(Task::Visit {
                        node: pattern,
                        pattern: true,
                    });
                }
                Task::Parameter(pattern) => reduction.parameter(pattern),
                Task::Discarded(item) => {
                    let binding = reduction.push(NodeKind::Binding, item, false);
                    reduction.push(NodeKind::Hole, item, false);
                    reduction.tasks.push(Task::Close(binding));
                    reduction.tasks.push(Task::Visit {
                        node: item,
                        pattern: false,
                    });
                }
            }
        }
        let mut nodes = reduction.nodes;
        nodes.runs_nothing = runs_nothing_of_each(&nodes, text, statement);
        nodes
    }
}

/// Whether nothing in each node runs where it stands: from the last node
/// to the first, so each answer reads those of its children, made
/// already. O(the nodes), each read with its children.
fn runs_nothing_of_each(nodes: &Nodes, text: &str, written: syntax::Statement<'_>) -> Vec<bool> {
    let statement = Statement {
        nodes,
        text,
        written,
    };
    let count = nodes.kinds.len();
    let mut answers = vec![false; count];
    for index in (0..count).rev() {
        let answer =
            statement.runs_nothing_given(Node::from_index(index), |part| answers[part.index()]);
        answers[index] = answer;
    }
    answers
}

impl Reduction<'_> {
    /// Makes the nodes of a written node, then leaves its children to
    /// make, and the nodes it closes after them. A pattern among the
    /// parameters of a lambda is the name of its parameter there, and its
    /// own nodes are made at the head of the body (`lambda`).
    fn visit(&mut self, node: syntax::Node, pattern: bool) {
        if !pattern && self.parameters.contains_key(&node) {
            self.parameter(node);
            return;
        }
        if let Some(value) = self.grouped(node) {
            self.tasks.push(Task::Visit {
                node: value,
                pattern,
            });
            return;
        }
        self.node(node);
        if self.statement.kind(node) == syntax::NodeKind::Lambda {
            self.lambda(node);
        }
        for index in std::mem::take(&mut self.opened) {
            self.tasks.push(Task::Close(index));
        }
        let children: Vec<syntax::Node> = self.statement.children(node).collect();
        // The statements of a block, but its value.
        let statements = match self.statement.expression(node) {
            syntax::Expression::Block { has_value, .. }
                if self.statement.kind(node) == syntax::NodeKind::Block =>
            {
                children.len().saturating_sub(usize::from(has_value))
            }
            syntax::Expression::Name(_)
            | syntax::Expression::Number(_)
            | syntax::Expression::Float(_)
            | syntax::Expression::String(_)
            | syntax::Expression::Hole
            | syntax::Expression::Sort
            | syntax::Expression::SelfValue
            | syntax::Expression::SelfType
            | syntax::Expression::Constructor { .. }
            | syntax::Expression::Marked { .. }
            | syntax::Expression::Operand { .. }
            | syntax::Expression::UnnamedConstructor { .. }
            | syntax::Expression::TupleType { .. }
            | syntax::Expression::Tuple { .. }
            | syntax::Expression::List { .. }
            | syntax::Expression::Array { .. }
            | syntax::Expression::Block { .. }
            | syntax::Expression::Type { .. }
            | syntax::Expression::Function { .. }
            | syntax::Expression::Lambda { .. }
            | syntax::Expression::Match { .. }
            | syntax::Expression::Loop { .. }
            | syntax::Expression::Operation { .. }
            | syntax::Expression::Error => 0,
        };
        for (position, child) in children.into_iter().enumerate().rev() {
            self.tasks
                .push(match position < statements && self.discarded(child) {
                    true => Task::Discarded(child),
                    false => Task::Visit {
                        node: child,
                        pattern: false,
                    },
                });
        }
        if let Some(patterns) = self.bodies.remove(&node) {
            self.tasks
                .extend(patterns.into_iter().rev().map(Task::Binding));
        }
    }

    /// What a block grouped where it only groups: the value it ends in,
    /// through the blocks of one value inside it, a loop over them.
    ///
    /// "A block with no statement inside an expression only groups"
    /// (`language/values.md`, Hoisting): `{ e }` is `e` as an entry, an
    /// item, an index, a count, the type or the default of a binder, a
    /// statement or the value of a block, a scrutinee and an operand of an
    /// operator. Where it does not only group it stays: "the body of a
    /// function, a lambda, a branch or a loop is a block of its own" (the
    /// same); a block under a mark is what the mark is on
    /// (`language/syntax.md`, Grammar, A mark); a block whose value is a
    /// `type`, marked or not, makes it one that nothing binds, which
    /// belongs to no module (`language/syntax.md`, Inductive types, A
    /// `type` inside another value); an entry with no name that is a bare
    /// name names the field of that name (Application), where `{ x }` is a
    /// value. And a block that is the whole value of a definition, a
    /// binding or a write, or the whole type a definition declares, is in
    /// no expression, and the text gives that whole value rules of its
    /// own: `static` stands only as the whole value of a definition at the
    /// top level (`language/values.md`, Constants and keys), `alloca`'s
    /// local is the name of the binding it is the whole value of
    /// (`language/library.md`), and a declared function type as written is
    /// read as the body is (`language/syntax.md`, Termination).
    fn grouped(&self, block: syntax::Node) -> Option<syntax::Node> {
        use syntax::{Expression, NodeKind as Written};
        let statement = self.statement;
        let value_of = |node: syntax::Node| match statement.expression(node) {
            Expression::Block {
                mut items,
                has_value: true,
            } if statement.kind(node) == Written::Block => match (items.next(), items.next()) {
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
        let mut value = value_of(block)?;
        while let Some(inner) = value_of(value) {
            value = inner;
        }
        let parent = self.parents[block.index()]?;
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
        if statement.kind(under) == Written::Type {
            return None;
        }
        let first = statement.children(parent).next() == Some(block);
        let fits = match statement.kind(parent) {
            Written::Entry
            | Written::List
            | Written::Array
            | Written::Index
            | Written::Binder
            | Written::Given
            | Written::Block
            | Written::Product
            | Written::Sum
            | Written::Comparison => true,
            // A scrutinee, not a branch.
            Written::Match => first,
            Written::Call | Written::Tuple | Written::UnnamedConstructor => {
                statement.kind(value) != Written::Name
            }
            Written::Error
            | Written::Definition
            | Written::Declaration
            | Written::External
            | Written::Binding
            | Written::Write
            | Written::Path
            | Written::Attributes
            | Written::Attribute
            | Written::Name
            | Written::Number
            | Written::Float
            | Written::String
            | Written::Hole
            | Written::Sort
            | Written::SelfValue
            | Written::SelfType
            | Written::Constructor
            | Written::Marked
            | Written::Operand
            | Written::Field
            | Written::Dereference
            | Written::Pointer
            | Written::Break
            | Written::Binders
            | Written::Variadic
            | Written::Type
            | Written::ConstructorDeclaration
            | Written::Function
            | Written::Lambda
            | Written::Branch
            | Written::Loop
            | Written::Alternatives
            | Written::As => false,
        };
        fits.then_some(value)
    }

    /// Whether a statement `e;` of a block is the binding of `e` to `_`:
    /// "a statement `e;` discards its value" as a binding by `_` does,
    /// and a call used as a statement puts in scope what one bound by a
    /// pattern that leaves its fields out does (`language/syntax.md`,
    /// Blocks, Bindings). The text keeps two statements apart, which stay
    /// as written, read through a block that only groups them: a `loop`,
    /// since "where no value is expected the loop is a statement", and a
    /// call or a `break` of a loop around it, which "ends its path: it is
    /// the last expression, or the last statement, of its block", where a
    /// binding's value is no place for it (`language/values.md`, `loop`).
    /// A loop is one whose body holds the statement, across no function
    /// or lambda; the checker tells whether a name hidden there still
    /// names it. O(the loops around the statement).
    fn discarded(&self, item: syntax::Node) -> bool {
        use syntax::{Expression, NodeKind as Written, Postfix, StatementForm};
        let statement = self.statement;
        if !matches!(statement.statement(item), StatementForm::Expression(_)) {
            return false;
        }
        let standing = self.grouped(item).unwrap_or(item);
        match statement.expression(standing) {
            Expression::Loop { .. } => statement.kind(standing) != Written::Loop,
            Expression::Operand { primary, postfixes } => {
                let Expression::Name(name) = statement.expression(primary) else {
                    return true;
                };
                let postfixes: Vec<Postfix<'_>> = postfixes
                    .map(|postfix| statement.postfix(postfix))
                    .collect();
                if !matches!(
                    postfixes[..],
                    [Postfix::Call(_)] | [Postfix::Break, Postfix::Call(_)]
                ) {
                    return true;
                }
                let called = statement.token_text(name);
                let mut around = self.loops[item.index()];
                while let Some(loop_node) = around {
                    if let Expression::Loop { name, .. } = statement.expression(loop_node)
                        && statement.token_text(name) == called
                    {
                        return false;
                    }
                    around = self.loops[loop_node.index()];
                }
                true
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
            | Expression::Error => true,
        }
    }

    /// A lambda reads a pattern among its parameters as a parameter of a
    /// name nobody wrote, and the binding of the pattern to that name at
    /// the head of its body (`language/syntax.md`, Functions, Lambdas: "a
    /// pattern is a binding by a pattern at the head of the body"). A name
    /// or `_` is a parameter as written.
    fn lambda(&mut self, lambda: syntax::Node) {
        let statement = self.statement;
        let syntax::Expression::Lambda { parameters, body } = statement.expression(lambda) else {
            return;
        };
        let mut patterns = Vec::new();
        for entry in parameters {
            let value = statement.entry(entry).value;
            if matches!(
                statement.pattern(value),
                syntax::Pattern::Name(_) | syntax::Pattern::Hole | syntax::Pattern::Error
            ) {
                continue;
            }
            let bytes = statement.node_bytes(value);
            let text = Id::from_index(self.nodes.texts.len());
            self.nodes.texts.push((bytes.start, bytes.end));
            let word = format!("({})", self.nodes.made_names.len() + 1);
            self.nodes.made_names.insert(text, word.into_boxed_str());
            self.parameters.insert(value, text);
            patterns.push(value);
        }
        if !patterns.is_empty() {
            self.bodies.insert(body, patterns);
        }
    }

    /// The name of the parameter a pattern of a lambda stands for, made
    /// from the pattern.
    fn parameter(&mut self, pattern: syntax::Node) {
        let Some(&text) = self.parameters.get(&pattern) else {
            return;
        };
        let index = self.push(NodeKind::Name, pattern, false);
        self.nodes.fields[index] = text.word();
    }

    /// Makes a node of `kind` from the written node `written`: open until
    /// what is made after it from the written subtree is made where
    /// `whole`, a leaf where not. Its index.
    fn push(&mut self, kind: NodeKind, written: syntax::Node, whole: bool) -> usize {
        let index = self.nodes.kinds.len();
        self.nodes.kinds.push(kind);
        self.nodes.bits.push(0);
        self.nodes.fields.push(0);
        self.nodes.written.push(written);
        self.nodes.ends.push(index as u32 + 1);
        if whole {
            self.opened.push(index);
        }
        index
    }

    /// The nodes of `.(entries)`, which reduces to a constructor with no
    /// name and the `Call` of its entries: as a primary, in an operand of
    /// its own where it stands alone, and as a postfix, a
    /// `ConstructorStep` and the `Call`.
    fn unnamed_constructor(&mut self, written: syntax::Node) {
        match self.in_operand[written.index()] {
            InOperand::No => {
                self.push(NodeKind::Operand, written, true);
                self.push(NodeKind::Constructor, written, false);
            }
            InOperand::Primary => {
                self.push(NodeKind::Constructor, written, false);
            }
            InOperand::Postfix => {
                self.push(NodeKind::ConstructorStep, written, false);
            }
        }
        self.push(NodeKind::Call, written, true);
    }

    /// The text of a token, made once for each token.
    fn text(&mut self, token: syntax::Token) -> Text {
        if let Some(&text) = self.texts_of_tokens.get(&token) {
            return text;
        }
        let bytes = self.statement.token_bytes(token);
        let text = Id::from_index(self.nodes.texts.len());
        self.nodes.texts.push((bytes.start, bytes.end));
        self.texts_of_tokens.insert(token, text);
        text
    }

    fn name(&mut self, index: usize, token: syntax::Token) {
        self.nodes.fields[index] = self.text(token).word();
    }

    /// A literal of a kind, the kind in its bits.
    fn literal(&mut self, index: usize, token: syntax::Token, kind: LiteralKind) -> bool {
        self.name(index, token);
        self.nodes.bits[index] |= kind.code();
        true
    }

    fn set(&mut self, index: usize, bit: u8, set: bool) {
        if set {
            self.nodes.bits[index] |= bit;
        }
    }

    /// Makes the nodes of a written node, each read through the form of
    /// its kind: an `Error` where the form does not fit.
    fn node(&mut self, node: syntax::Node) {
        use syntax::{
            BinderForm, Expression, NodeKind as Written, Pattern, Postfix, StatementForm,
        };
        let statement = self.statement;
        if statement.kind(node) == Written::UnnamedConstructor {
            let fits = match self.in_operand[node.index()] {
                InOperand::Postfix => !matches!(statement.postfix(node), Postfix::Error),
                InOperand::No | InOperand::Primary => {
                    !matches!(statement.expression(node), Expression::Error)
                }
            };
            match fits {
                true => self.unnamed_constructor(node),
                false => {
                    self.push(NodeKind::Error, node, true);
                }
            }
            return;
        }
        let index = self.push(NodeKind::Error, node, true);
        let mut kind = kind_of(statement.kind(node));
        let fits = match statement.kind(node) {
            Written::Error | Written::UnnamedConstructor => false,
            Written::Definition | Written::Declaration | Written::External => {
                self.set(index, bit::ATTRIBUTES, statement.attributes(node).is_some());
                match statement.statement(node) {
                    StatementForm::Definition {
                        public,
                        name,
                        declared_type,
                        ..
                    } => {
                        self.set(index, bit::PUBLIC, public);
                        self.set(index, bit::TYPED, declared_type.is_some());
                        self.name(index, name);
                        true
                    }
                    StatementForm::Declaration { public, name, .. } => {
                        self.set(index, bit::PUBLIC, public);
                        self.name(index, name);
                        true
                    }
                    StatementForm::External {
                        public,
                        name,
                        symbol,
                        ..
                    } => {
                        self.set(index, bit::PUBLIC, public);
                        self.name(index, name);
                        // The symbol is the text after the name.
                        if let Some(symbol) = symbol {
                            self.set(index, bit::SYMBOL, true);
                            let text = self.text(symbol);
                            debug_assert_eq!(text.index(), self.nodes.fields[index] as usize);
                        }
                        true
                    }
                    StatementForm::Binding { .. }
                    | StatementForm::Write { .. }
                    | StatementForm::Expression(_)
                    | StatementForm::Error => false,
                }
            }
            Written::Binding => match statement.statement(node) {
                StatementForm::Binding { exits, .. } => {
                    self.set(index, bit::EXITS, exits.is_some());
                    true
                }
                StatementForm::Definition { .. }
                | StatementForm::Declaration { .. }
                | StatementForm::External { .. }
                | StatementForm::Write { .. }
                | StatementForm::Expression(_)
                | StatementForm::Error => false,
            },
            Written::Write => matches!(statement.statement(node), StatementForm::Write { .. }),
            // The name of a write is its path's, its first token.
            Written::Path => {
                self.name(index, statement.first_token(node));
                true
            }
            Written::Attributes | Written::Binders => true,
            Written::Attribute => {
                self.name(index, statement.attribute(node).name);
                true
            }
            Written::Name
            | Written::Number
            | Written::Float
            | Written::String
            | Written::Constructor => match statement.expression(node) {
                Expression::Name(token) => {
                    self.name(index, token);
                    true
                }
                Expression::Number(token) => self.literal(index, token, LiteralKind::Number),
                Expression::Float(token) => self.literal(index, token, LiteralKind::Float),
                Expression::String(token) => self.literal(index, token, LiteralKind::String),
                Expression::Constructor { name } => {
                    self.set(index, bit::NAMED, true);
                    self.name(index, name);
                    true
                }
                Expression::Hole
                | Expression::Sort
                | Expression::SelfValue
                | Expression::SelfType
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
                | Expression::Error => false,
            },
            Written::Hole
            | Written::Sort
            | Written::SelfValue
            | Written::SelfType
            | Written::Tuple
            | Written::List
            | Written::Lambda
            | Written::Match => !matches!(statement.expression(node), Expression::Error),
            Written::Marked => match statement.expression(node) {
                Expression::Marked {
                    mark,
                    lowest,
                    constant,
                    ..
                } => {
                    self.nodes.bits[index] |= syntax::Mark::code(mark);
                    self.set(index, bit::LOWEST, lowest);
                    self.set(index, bit::CONSTANT, constant);
                    true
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
                | Expression::Error => false,
            },
            Written::Operand => !matches!(statement.expression(node), Expression::Error),
            Written::Array => !matches!(statement.expression(node), Expression::Error),
            Written::Block => match statement.expression(node) {
                Expression::Block { has_value, .. } => {
                    self.set(index, bit::VALUE, has_value);
                    true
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
                | Expression::Type { .. }
                | Expression::Function { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => false,
            },
            Written::Type => match statement.expression(node) {
                Expression::Type {
                    name, parameters, ..
                } => {
                    self.set(index, bit::PARAMETERS, parameters.is_some());
                    if let Some(name) = name {
                        self.set(index, bit::NAMED, true);
                        self.name(index, name);
                    }
                    true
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
                | Expression::Function { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => false,
            },
            Written::Function => match statement.expression(node) {
                // With no body it is a function type, which has no label
                // (`language/syntax.md`, Grammar, `function`).
                Expression::Function {
                    result, body: None, ..
                } => {
                    self.set(index, bit::RESULT, result.is_some());
                    kind = NodeKind::FunctionType;
                    true
                }
                Expression::Function {
                    name,
                    result,
                    body: Some(_),
                    ..
                } => {
                    self.set(index, bit::RESULT, result.is_some());
                    if let Some(name) = name {
                        self.set(index, bit::NAMED, true);
                        self.name(index, name);
                    }
                    true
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
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => false,
            },
            Written::Loop => match statement.expression(node) {
                Expression::Loop {
                    name,
                    invariants,
                    unbounded,
                    ..
                } => {
                    self.set(index, bit::PARAMETERS, invariants.is_some());
                    self.set(index, bit::UNBOUNDED, unbounded);
                    self.name(index, name);
                    true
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
                | Expression::Operation { .. }
                | Expression::Error => false,
            },
            Written::Product | Written::Sum | Written::Comparison => {
                match statement.expression(node) {
                    Expression::Operation { operands, .. } => {
                        self.nodes.fields[index] = self.nodes.operators.len() as u32;
                        let mut fits = true;
                        for (operator, _) in operands.skip(1) {
                            match operator.and_then(Operator::of) {
                                Some(operator) => self.nodes.operators.push(operator),
                                None => fits = false,
                            }
                        }
                        fits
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
                    | Expression::Error => false,
                }
            }
            Written::Call
            | Written::Dereference
            | Written::Pointer
            | Written::Break
            | Written::Index => !matches!(statement.postfix(node), Postfix::Error),
            Written::Field => match statement.postfix(node) {
                Postfix::Field(name) => {
                    self.name(index, name);
                    true
                }
                Postfix::Call(_)
                | Postfix::Dereference
                | Postfix::Pointer
                | Postfix::Break
                | Postfix::Index(_)
                | Postfix::UnnamedConstructor(_)
                | Postfix::Error => false,
            },
            Written::Entry => {
                let entry = statement.entry(node);
                self.set(index, bit::PUBLIC, entry.public);
                if let Some(name) = entry.name {
                    self.set(index, bit::NAMED, true);
                    self.name(index, name);
                }
                true
            }
            Written::Binder | Written::Given | Written::Variadic => match statement.binder(node) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    self.name(index, name);
                    true
                }
                BinderForm::Variadic => true,
                BinderForm::Error => false,
            },
            Written::ConstructorDeclaration => {
                let constructor = statement.constructor(node);
                self.set(index, bit::PUBLIC, constructor.public);
                self.set(index, bit::PARAMETERS, constructor.fields.is_some());
                if let Some(name) = constructor.name {
                    self.set(index, bit::NAMED, true);
                    self.name(index, name);
                }
                true
            }
            Written::Branch => statement.branch(node).is_some(),
            Written::Alternatives => true,
            Written::As => match statement.pattern(node) {
                Pattern::As { name, .. } => {
                    self.name(index, name);
                    true
                }
                Pattern::Name(_)
                | Pattern::Hole
                | Pattern::Constructor { .. }
                | Pattern::UnnamedConstructor { .. }
                | Pattern::Tuple { .. }
                | Pattern::Alternatives(_)
                | Pattern::Error => false,
            },
        };
        if fits {
            self.nodes.kinds[index] = kind;
        }
    }
}

fn kind_of(kind: syntax::NodeKind) -> NodeKind {
    use syntax::NodeKind as Written;
    match kind {
        Written::Error => NodeKind::Error,
        Written::Definition => NodeKind::Definition,
        Written::Declaration => NodeKind::Declaration,
        Written::External => NodeKind::External,
        Written::Binding => NodeKind::Binding,
        Written::Write => NodeKind::Write,
        Written::Path => NodeKind::Path,
        Written::Attributes => NodeKind::Attributes,
        Written::Attribute => NodeKind::Attribute,
        Written::Name => NodeKind::Name,
        Written::Number | Written::Float | Written::String => NodeKind::Literal,
        Written::Hole => NodeKind::Hole,
        Written::Sort => NodeKind::Sort,
        Written::SelfValue => NodeKind::SelfValue,
        Written::SelfType => NodeKind::SelfType,
        Written::Constructor => NodeKind::Constructor,
        Written::Marked => NodeKind::Marked,
        Written::Operand => NodeKind::Operand,
        Written::Call => NodeKind::Call,
        Written::Field => NodeKind::Field,
        Written::Dereference => NodeKind::Dereference,
        Written::Pointer => NodeKind::Pointer,
        Written::Break => NodeKind::Break,
        Written::Index => NodeKind::Index,
        // Made by `unnamed_constructor`.
        Written::UnnamedConstructor => NodeKind::Error,
        Written::Entry => NodeKind::Entry,
        Written::Binders => NodeKind::Binders,
        Written::Binder => NodeKind::Binder,
        Written::Given => NodeKind::Given,
        Written::Variadic => NodeKind::Variadic,
        Written::Tuple => NodeKind::Tuple,
        Written::List => NodeKind::List,
        Written::Array => NodeKind::Array,
        Written::Block => NodeKind::Block,
        Written::Type => NodeKind::Type,
        Written::ConstructorDeclaration => NodeKind::ConstructorDeclaration,
        Written::Function => NodeKind::Function,
        Written::Lambda => NodeKind::Lambda,
        Written::Match => NodeKind::Match,
        Written::Branch => NodeKind::Branch,
        Written::Loop => NodeKind::Loop,
        Written::Product => NodeKind::Product,
        Written::Sum => NodeKind::Sum,
        Written::Comparison => NodeKind::Comparison,
        Written::Alternatives => NodeKind::Alternatives,
        Written::As => NodeKind::As,
    }
}
