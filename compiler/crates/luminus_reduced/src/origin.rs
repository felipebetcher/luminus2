//! Where the nodes and the names of a reduced statement were written.
//!
//! The origin of a node is the node of the syntax tree it was made from,
//! one entry of a table beside the nodes; the origin of a text, a name or
//! a literal, is its bytes. What reads an origin says where something was
//! written, writes a fix, or quotes the source in a message; a rule reads
//! the forms. So only what reports reads it (`luminus_cli/tests/
//! structure.rs`, `ORIGIN_READERS`).
//!
//! A position is a place in the order of the source within the statement:
//! that of a token, so a node starts at its first token and ends after its
//! last.
//!
//! Time: a position, the bytes of a token or of a name, O(1); the bytes or
//! the text of a node, O(the length of its last token); the tokens of a
//! node, O(their length). Space: none beyond the table.

use std::ops::Range;

use luminus_syntax as syntax;

use crate::nodes::{Node, Text};
use crate::statement::Statement;

/// Where the parts of one statement were written.
#[derive(Clone, Copy)]
pub struct Origin<'file> {
    pub(crate) statement: Statement<'file>,
}

impl<'file> Origin<'file> {
    fn written(self, node: Node) -> syntax::Node {
        self.statement.nodes.written[node.index()]
    }

    fn source(self) -> syntax::Statement<'file> {
        self.statement.written
    }

    /// The written node a node was made from, for what reads the tree
    /// beside the reduced form: the test of the forms, and the rewrites
    /// of the test of meetings, which find their places in the tree.
    #[must_use]
    pub fn written_node(self, node: Node) -> syntax::Node {
        self.written(node)
    }

    /// The bytes of a node in its file, from its first token to its last.
    #[must_use]
    pub fn node_bytes(self, node: Node) -> Range<u32> {
        self.source().node_bytes(self.written(node))
    }

    /// The text of a node, from its first token to its last.
    #[must_use]
    pub fn node_text(self, node: Node) -> &'file str {
        self.source().node_text(self.written(node))
    }

    /// The bytes of a text, a name or a literal, in its file.
    #[must_use]
    pub fn text_bytes(self, text: Text) -> Range<u32> {
        self.statement.bytes_of_text(text)
    }

    /// The bytes of the first token of a node. A node with no token gives
    /// the token it stands before.
    #[must_use]
    pub fn first_bytes(self, node: Node) -> Range<u32> {
        let source = self.source();
        source.token_bytes(source.first_token(self.written(node)))
    }

    /// The text of the first token of a node.
    #[must_use]
    pub fn first_text(self, node: Node) -> &'file str {
        let source = self.source();
        source.token_text(source.first_token(self.written(node)))
    }

    /// The bytes of the token written just before a node, where its
    /// statement has one.
    #[must_use]
    pub fn before_bytes(self, node: Node) -> Option<Range<u32>> {
        let source = self.source();
        let first = source.first_token(self.written(node)).index();
        let before = first.checked_sub(1)?;
        Some(source.token_bytes(syntax::Token::from_index(before)))
    }

    /// The tokens of a node in the order of the source, each its text and
    /// its bytes.
    pub fn tokens(self, node: Node) -> impl Iterator<Item = (&'file str, Range<u32>)> {
        let source = self.source();
        source
            .tokens(self.written(node))
            .map(move |token| (source.token_text(token), source.token_bytes(token)))
    }

    /// Where a node starts: the position of its first token.
    #[must_use]
    pub fn start(self, node: Node) -> u32 {
        self.source().first_token(self.written(node)).index() as u32
    }

    /// Where a node ends: the position after its last token.
    #[must_use]
    pub fn end(self, node: Node) -> u32 {
        let source = self.source();
        let written = self.written(node);
        (source.first_token(written).index() + source.token_count(written)) as u32
    }

    /// Each token of the statement written as a name, its text and its
    /// position, in the order of the source. O(the tokens).
    pub fn written_names(self) -> impl Iterator<Item = (&'file str, u32)> {
        let source = self.source();
        source
            .tokens(source.root())
            .filter(move |&token| source.token_kind(token) == syntax::TokenKind::Name)
            .map(move |token| (source.token_text(token), token.index() as u32))
    }
}
