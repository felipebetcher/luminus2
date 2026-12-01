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
//! it is first asked for: the nodes of the tree in their order, each read
//! through the form of its kind, with no stack. A node of the tree whose
//! form does not fit its kind, which no tree holds outside an `Error`, is
//! an `Error` node here.
//!
//! Time: O(the nodes and the texts of the statement) to make it, and O(1)
//! to read a node, a child, a field or a text. Space: 14 bytes a node
//! (kind 1, bits 1, end 4, field 4, origin 4), 8 a text, 1 an operator.

use luminus_structures::{Id, Map};
use luminus_syntax as syntax;

/// What a `Node` indexes.
pub struct NodeOfStatement;

/// What a `Name` and a `Literal` index.
pub struct TextOfStatement;

/// The n-th node of its top-level statement, in preorder.
pub type Node = Id<NodeOfStatement>;

/// A name a form writes: of a binder, a field, a constructor, a label, an
/// entry or a definition. Read by `Statement::text`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Name(pub(crate) Id<TextOfStatement>);

/// A number, a float or a string as written. Read by `Statement::digits`,
/// `Statement::number` and `Statement::bytes`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Literal(pub(crate) Id<TextOfStatement>);

impl Name {
    /// The name as one word, never zero, as a place keeps it.
    #[must_use]
    pub fn word(self) -> u32 {
        self.0.word()
    }

    /// The name a word stands for; zero stands for none.
    #[must_use]
    pub fn from_word(word: u32) -> Option<Self> {
        Id::from_word(word).map(Self)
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
    Number,
    Float,
    String,
    /// `_`.
    Hole,
    /// `Type`.
    Sort,
    /// `self`.
    SelfValue,
    /// `Self`.
    SelfType,
    /// `.Name`.
    Constructor,
    /// A mark, `constant`, or both, before an operand. The operand.
    Marked,
    /// A primary and the postfixes after it. The primary, then `Call`,
    /// `Field`, `Dereference`, `Pointer`, `Break`, `Index` and
    /// `UnnamedConstructor` nodes.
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
    /// `.(entries)`. The entries.
    UnnamedConstructor,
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
    /// result], [the `Block`].
    Function,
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
            _ => return None,
        })
    }
}

/// The bits of the form of a node. What a bit says depends on the kind.
pub(crate) mod bit {
    pub(crate) const PUBLIC: u8 = 1;
    pub(crate) const NAMED: u8 = 2;
    /// A declared type, or a list of parameters or fields.
    pub(crate) const TYPED: u8 = 4;
    pub(crate) const PARAMETERS: u8 = 4;
    /// Attributes, a result, or `constant`.
    pub(crate) const ATTRIBUTES: u8 = 8;
    pub(crate) const RESULT: u8 = 8;
    pub(crate) const CONSTANT: u8 = 8;
    /// A C symbol, the branches after `else`, or a body.
    pub(crate) const SYMBOL: u8 = 16;
    pub(crate) const EXITS: u8 = 16;
    pub(crate) const BODY: u8 = 16;
    pub(crate) const UNBOUNDED: u8 = 32;
    /// The last child of a block is its value.
    pub(crate) const VALUE: u8 = 1;
    /// The bits of a `Marked` that hold its mark, zero for none.
    pub(crate) const MARK: u8 = 7;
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
}

/// The making of the nodes of one statement.
struct Reduction<'tree> {
    statement: syntax::Statement<'tree>,
    nodes: Nodes,
    /// The text made for each token that is one, by the token.
    texts_of_tokens: Map<syntax::Token, Id<TextOfStatement>>,
}

impl Nodes {
    /// The nodes of a statement of the syntax tree. O(its nodes and its
    /// texts).
    pub(crate) fn reduce(statement: syntax::Statement<'_>) -> Self {
        let count = statement.node_count();
        let mut reduction = Reduction {
            statement,
            nodes: Self {
                kinds: Vec::with_capacity(count),
                bits: vec![0; count],
                ends: vec![0; count],
                fields: vec![0; count],
                texts: Vec::new(),
                operators: Vec::new(),
                written: Vec::with_capacity(count),
            },
            texts_of_tokens: Map::default(),
        };
        for index in 0..count {
            let written = syntax::Node::from_index(index);
            reduction.nodes.written.push(written);
            let kind = reduction.node(index, written);
            reduction.nodes.kinds.push(kind);
        }
        // The end of a subtree is that of its last child, or the node
        // itself: from the last node back, each child is read once.
        for index in (0..count).rev() {
            let last = statement.children(syntax::Node::from_index(index)).last();
            reduction.nodes.ends[index] = last.map_or(index as u32 + 1, |child| {
                reduction.nodes.ends[child.index()]
            });
        }
        reduction.nodes
    }
}

impl Reduction<'_> {
    /// The text of a token, made once for each token.
    fn text(&mut self, token: syntax::Token) -> Id<TextOfStatement> {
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

    fn set(&mut self, index: usize, bit: u8, set: bool) {
        if set {
            self.nodes.bits[index] |= bit;
        }
    }

    /// Reads the node at `index` through the form of its kind, and gives
    /// its kind: `Error` where the form does not fit.
    fn node(&mut self, index: usize, node: syntax::Node) -> NodeKind {
        use syntax::{
            BinderForm, Expression, NodeKind as Written, Pattern, Postfix, StatementForm,
        };
        let statement = self.statement;
        let fits = match statement.kind(node) {
            Written::Error => return NodeKind::Error,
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
                    _ => false,
                }
            }
            Written::Binding => match statement.statement(node) {
                StatementForm::Binding { exits, .. } => {
                    self.set(index, bit::EXITS, exits.is_some());
                    true
                }
                _ => false,
            },
            Written::Write => match statement.statement(node) {
                StatementForm::Write { name, .. } => {
                    // The name is the path's, its first child.
                    self.name(index + 1, name);
                    true
                }
                _ => false,
            },
            Written::Path | Written::Attributes | Written::Binders => true,
            Written::Attribute => {
                self.name(index, statement.attribute(node).name);
                true
            }
            Written::Name
            | Written::Number
            | Written::Float
            | Written::String
            | Written::Constructor => match statement.expression(node) {
                Expression::Name(token)
                | Expression::Number(token)
                | Expression::Float(token)
                | Expression::String(token)
                | Expression::Constructor { name: token } => {
                    self.name(index, token);
                    true
                }
                _ => false,
            },
            Written::Hole
            | Written::Sort
            | Written::SelfValue
            | Written::SelfType
            | Written::UnnamedConstructor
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
                    self.nodes.bits[index] |= mark.map_or(0, |mark| mark as u8 + 1);
                    self.set(index, bit::LOWEST, lowest);
                    self.set(index, bit::CONSTANT, constant);
                    true
                }
                _ => false,
            },
            Written::Operand => {
                // Read as a pattern, an operand is a constructor named by
                // the second token of its primary.
                if let Pattern::Constructor { name, .. } = statement.pattern(node) {
                    self.name(index, name);
                }
                !matches!(statement.expression(node), Expression::Error)
            }
            Written::Array => !matches!(statement.expression(node), Expression::Error),
            Written::Block => match statement.expression(node) {
                Expression::Block { has_value, .. } => {
                    self.set(index, bit::VALUE, has_value);
                    true
                }
                _ => false,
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
                _ => false,
            },
            Written::Function => match statement.expression(node) {
                Expression::Function {
                    name, result, body, ..
                } => {
                    self.set(index, bit::RESULT, result.is_some());
                    self.set(index, bit::BODY, body.is_some());
                    if let Some(name) = name {
                        self.set(index, bit::NAMED, true);
                        self.name(index, name);
                    }
                    true
                }
                _ => false,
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
                _ => false,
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
                    _ => false,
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
                _ => false,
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
                _ => false,
            },
        };
        if fits {
            kind_of(statement.kind(node))
        } else {
            NodeKind::Error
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
        Written::Number => NodeKind::Number,
        Written::Float => NodeKind::Float,
        Written::String => NodeKind::String,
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
        Written::UnnamedConstructor => NodeKind::UnnamedConstructor,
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
