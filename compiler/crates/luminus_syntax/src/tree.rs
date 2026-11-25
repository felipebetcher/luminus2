//! The tree of one file: its tokens, its nodes and its top-level statements.
//!
//! The nodes of a statement lie in preorder: a node, then the nodes of its
//! first child, then those of the next. A node holds where its subtree ends,
//! so its children are walked by going from one to the end of its subtree,
//! and a subtree is one run of nodes over one run of tokens. There is no
//! pointer and no list on the side.
//!
//! A node is five numbers in five arrays, 14 bytes: its kind (1), its flags
//! (1), its first token (4), how many tokens it covers (4) and the end of
//! its subtree (4). A token is 5 bytes (`lexer`). The first token and the
//! end of the subtree are counted from the top-level statement the node is
//! in, so the nodes of a statement are the same bytes wherever the
//! statement stands in its file: when text before it changes, only the two
//! numbers of the statement and the offsets of its tokens move.
//!
//! Comments and white space are not in the tree. They are the bytes between
//! two tokens, and every token and every node gives its exact bytes, so an
//! edit of a range of bytes loses nothing it does not touch.
//!
//! Zig holds its tree as arrays of small nodes with places found from the
//! tokens (`lib/std/zig/Ast.zig`); its nodes name their children by index,
//! where these lie in order, as the subtrees of Carbon's tree do
//! (`toolchain/parse/tree.h`), but parent first, since the elaborator reads
//! a parent before its children.
//!
//! A node of a kind other than `Error` has the whole shape of its form and
//! no syntax error inside it. What the parser could not finish, and
//! everything around an error up to its statement, is an `Error` node.

use std::ops::Range;

use luminus_structures::Id;

use crate::error::SyntaxError;
use crate::token::{TokenKind, token_end};

/// Declares the kinds of node, each written once: the enum, every kind in
/// order (`ALL`) and the name of each.
macro_rules! node_kinds {
    (
        $(#[$outer:meta])*
        pub enum NodeKind { $($(#[$doc:meta])* $kind:ident,)* }
    ) => {
        $(#[$outer])*
        pub enum NodeKind { $($(#[$doc])* $kind,)* }

        impl NodeKind {
            /// Every kind, in order: `ALL[kind as usize]` is `kind`.
            pub const ALL: [NodeKind; NodeKind::COUNT] = [$(NodeKind::$kind),*];

            /// The name of the kind, as the enum writes it.
            pub fn name(self) -> &'static str {
                match self {
                    $(NodeKind::$kind => stringify!($kind),)*
                }
            }
        }
    };
}

node_kinds! {
/// What a node is. The children of each kind are listed in order; a part in
/// brackets is there when the flag named after it is set.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::Datum, luminus_rules::ContentOrder)]
#[repr(u8)]
pub enum NodeKind {
    /// What holds a syntax error. Its children are what was read.
    Error,
    /// `name = value;` or `name: type = value;`. [`Attributes`], [the
    /// type], the value.
    Definition,
    /// `name: type;`. The type.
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
}

impl NodeKind {
    /// How many kinds there are: a table by kind holds as many.
    pub const COUNT: usize = Self::As as usize + 1;
}

/// The flags of a node. What a bit says depends on the kind.
pub(crate) mod flag {
    pub(crate) const PUBLIC: u8 = 1;
    pub(crate) const NAMED: u8 = 2;
    /// A declared type, a default, or a list of parameters or fields.
    pub(crate) const TYPED: u8 = 4;
    pub(crate) const DEFAULT: u8 = 4;
    pub(crate) const PARAMETERS: u8 = 4;
    /// Attributes, or a result.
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

/// What a `Token` indexes.
pub struct TokenOfStatement;

/// What a `Node` indexes.
pub struct NodeOfStatement;

/// A token is numbered as its statement reads: by where it stands.
impl luminus_structures::InText for TokenOfStatement {}

/// A node is numbered in preorder of its statement: by where it stands.
impl luminus_structures::InText for NodeOfStatement {}

/// The n-th token of its top-level statement.
pub type Token = Id<TokenOfStatement>;

/// The n-th node of its top-level statement, in preorder.
pub type Node = Id<NodeOfStatement>;

/// A node as the parser finishes it: after its children, with the token it
/// starts at counted from the start of the file.
#[derive(Clone, Copy)]
pub(crate) struct Record {
    pub(crate) kind: NodeKind,
    pub(crate) flags: u8,
    pub(crate) first_token: u32,
    pub(crate) token_count: u32,
    /// The nodes of its subtree, itself included.
    pub(crate) size: u32,
}

/// Where a top-level statement starts in the arrays of its file.
#[derive(Clone, Copy)]
struct StatementStart {
    token: u32,
    node: u32,
}

/// The tree of one file.
pub struct SyntaxTree {
    text: String,
    token_kinds: Vec<TokenKind>,
    token_starts: Vec<u32>,
    node_kinds: Vec<NodeKind>,
    node_flags: Vec<u8>,
    node_first_tokens: Vec<u32>,
    node_token_counts: Vec<u32>,
    node_ends: Vec<u32>,
    statements: Vec<StatementStart>,
    errors: Vec<SyntaxError>,
}

impl SyntaxTree {
    pub(crate) fn new(text: String, token_kinds: Vec<TokenKind>, token_starts: Vec<u32>) -> Self {
        Self {
            text,
            token_kinds,
            token_starts,
            node_kinds: Vec::new(),
            node_flags: Vec::new(),
            node_first_tokens: Vec::new(),
            node_token_counts: Vec::new(),
            node_ends: Vec::new(),
            statements: Vec::new(),
            errors: Vec::new(),
        }
    }

    pub(crate) fn token_kinds(&self) -> &[TokenKind] {
        &self.token_kinds
    }

    /// The bytes of the tokens from `first` to before `end`, both counted
    /// from the start of the file.
    pub(crate) fn bytes_of_tokens(&self, first: u32, end: u32) -> Range<u32> {
        let start = self.token_starts[first as usize];
        if end <= first {
            return start..start;
        }
        let last = end as usize - 1;
        let last_start = self.token_starts[last] as usize;
        let last_end = token_end(self.token_kinds[last], self.text.as_bytes(), last_start);
        start..last_end as u32
    }

    /// Adds a top-level statement that starts at the token `first_token`
    /// from its nodes in postorder, the last of which is its root.
    ///
    /// A node stands after all its ancestors in preorder and before them
    /// in postorder, and nothing else moves across it. So the node whose
    /// subtree starts at `start` in postorder, under `depth` ancestors,
    /// goes to `start + depth`. The pass reads the nodes from the root
    /// back, keeping where the subtrees of the ancestors of the node it
    /// reads start, so each node is written once: O(nodes) in time, and
    /// O(the depth of the statement) in space while it runs.
    pub(crate) fn push_statement(&mut self, first_token: u32, records: &[Record]) {
        let base = self.node_kinds.len();
        let end = base + records.len();
        self.node_kinds.resize(end, NodeKind::Error);
        self.node_flags.resize(end, 0);
        self.node_first_tokens.resize(end, 0);
        self.node_token_counts.resize(end, 0);
        self.node_ends.resize(end, 0);
        let mut ancestors: Vec<usize> = Vec::new();
        for (index, record) in records.iter().enumerate().rev() {
            let start = index + 1 - record.size as usize;
            while ancestors.last().is_some_and(|&ancestor| ancestor > index) {
                ancestors.pop();
            }
            let place = start + ancestors.len();
            let node = base + place;
            self.node_kinds[node] = record.kind;
            self.node_flags[node] = record.flags;
            self.node_first_tokens[node] = record.first_token - first_token;
            self.node_token_counts[node] = record.token_count;
            self.node_ends[node] = (place + record.size as usize) as u32;
            ancestors.push(start);
        }
        self.statements.push(StatementStart {
            token: first_token,
            node: base as u32,
        });
    }

    pub(crate) fn set_errors(&mut self, errors: Vec<SyntaxError>) {
        self.errors = errors;
    }

    /// The text the tree was made from.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// The top-level statements, in the order of the file.
    pub fn statements(&self) -> impl ExactSizeIterator<Item = Statement<'_>> {
        self.statements
            .iter()
            .map(|&start| Statement { tree: self, start })
    }

    /// The syntax errors of the file, in the order of the file.
    #[must_use]
    pub fn errors(&self) -> &[SyntaxError] {
        &self.errors
    }

    /// How many tokens the file has.
    #[must_use]
    pub fn token_count(&self) -> usize {
        self.token_kinds.len() - 1
    }

    /// How many nodes the file has.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.node_kinds.len()
    }
}

/// One top-level statement of a tree. Every token and node of it is read
/// through it, each in O(1) but where said otherwise.
#[derive(Clone, Copy)]
pub struct Statement<'tree> {
    tree: &'tree SyntaxTree,
    start: StatementStart,
}

impl<'tree> Statement<'tree> {
    /// The node of the whole statement.
    #[must_use]
    pub fn root(self) -> Node {
        Node::from_index(0)
    }

    #[must_use]
    pub fn kind(self, node: Node) -> NodeKind {
        self.tree.node_kinds[self.node_index(node)]
    }

    pub(crate) fn flags(self, node: Node) -> u8 {
        self.tree.node_flags[self.node_index(node)]
    }

    /// The children of a node, in order.
    #[must_use]
    pub fn children(self, node: Node) -> Children<'tree> {
        Children {
            statement: self,
            next: node.index() as u32 + 1,
            end: self.tree.node_ends[self.node_index(node)],
        }
    }

    /// The first token of a node. A node with no token gives the token it
    /// stands before.
    #[must_use]
    pub fn first_token(self, node: Node) -> Token {
        Token::from_index(self.tree.node_first_tokens[self.node_index(node)] as usize)
    }

    /// How many tokens a node covers.
    #[must_use]
    pub fn token_count(self, node: Node) -> usize {
        self.tree.node_token_counts[self.node_index(node)] as usize
    }

    /// How many nodes the statement has.
    #[must_use]
    pub fn node_count(self) -> usize {
        self.tree.node_ends[self.start.node as usize] as usize
    }

    #[must_use]
    pub fn token_kind(self, token: Token) -> TokenKind {
        self.tree.token_kinds[self.token_index(token)]
    }

    /// The text of a token, found in O(its length).
    #[must_use]
    pub fn token_text(self, token: Token) -> &'tree str {
        let bytes = self.token_bytes(token);
        &self.tree.text[bytes.start as usize..bytes.end as usize]
    }

    /// The bytes of a token in its file, found in O(its length).
    #[must_use]
    pub fn token_bytes(self, token: Token) -> Range<u32> {
        let index = self.token_index(token) as u32;
        self.tree.bytes_of_tokens(index, index + 1)
    }

    /// The bytes of a node in its file, from its first token to its last,
    /// found in O(the length of its last token).
    #[must_use]
    pub fn node_bytes(self, node: Node) -> Range<u32> {
        let first = self.token_index(self.first_token(node)) as u32;
        self.tree
            .bytes_of_tokens(first, first + self.token_count(node) as u32)
    }

    /// The text of a node, from its first token to its last.
    #[must_use]
    pub fn node_text(self, node: Node) -> &'tree str {
        let bytes = self.node_bytes(node);
        &self.tree.text[bytes.start as usize..bytes.end as usize]
    }

    /// The tokens a node covers, in the order of the source.
    pub fn tokens(self, node: Node) -> impl Iterator<Item = Token> {
        let first = self.first_token(node);
        (0..self.token_count(node)).map(move |offset| self.token_after(first, offset))
    }

    /// The token `offset` places after `token`.
    pub(crate) fn token_after(self, token: Token, offset: usize) -> Token {
        Token::from_index(token.index() + offset)
    }

    fn node_index(self, node: Node) -> usize {
        self.start.node as usize + node.index()
    }

    fn token_index(self, token: Token) -> usize {
        self.start.token as usize + token.index()
    }
}

/// The children of a node not yet walked. The next one is found in O(1).
#[derive(Clone, Copy)]
pub struct Children<'tree> {
    statement: Statement<'tree>,
    next: u32,
    end: u32,
}

impl Children<'_> {
    /// Whether every child was walked.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.next == self.end
    }
}

impl Iterator for Children<'_> {
    type Item = Node;

    fn next(&mut self) -> Option<Node> {
        if self.next == self.end {
            return None;
        }
        let node = Node::from_index(self.next as usize);
        self.next = self.statement.tree.node_ends[self.statement.node_index(node)];
        Some(node)
    }
}
