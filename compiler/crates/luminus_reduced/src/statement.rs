//! One top-level statement of a reduced file, through which its nodes,
//! their children and their texts are read.
//!
//! Time: each read is O(1), but the value of a number and the bytes of a
//! string, O(the length of the literal). Space: a `Statement` and a
//! `Children` are a few words, copied freely.

use std::ops::Range;

use luminus_syntax as syntax;

use crate::nodes::{Literal, Name, Node, NodeKind, Nodes, Text};
use crate::origin::Origin;

/// One top-level statement. Every node and text of it is read through it.
#[derive(Clone, Copy)]
pub struct Statement<'file> {
    pub(crate) nodes: &'file Nodes,
    /// The text of the file.
    pub(crate) text: &'file str,
    /// The statement of the syntax tree it was made from: its origin.
    pub(crate) written: syntax::Statement<'file>,
}

impl<'file> Statement<'file> {
    /// The node of the whole statement.
    #[must_use]
    pub fn root(self) -> Node {
        Node::from_index(0)
    }

    #[must_use]
    pub fn kind(self, node: Node) -> NodeKind {
        self.nodes.kinds[node.index()]
    }

    pub(crate) fn bits(self, node: Node) -> u8 {
        self.nodes.bits[node.index()]
    }

    pub(crate) fn has(self, node: Node, bit: u8) -> bool {
        self.bits(node) & bit != 0
    }

    pub(crate) fn field(self, node: Node) -> u32 {
        self.nodes.fields[node.index()]
    }

    /// The name a node writes, where its kind writes one.
    pub(crate) fn name_of(self, node: Node) -> Name {
        Name(Text::from_word(self.field(node)).expect("the kind of the node writes a name"))
    }

    /// The children of a node, in order.
    #[must_use]
    pub fn children(self, node: Node) -> Children<'file> {
        Children {
            nodes: self.nodes,
            next: node.index() as u32 + 1,
            end: self.nodes.ends[node.index()],
        }
    }

    /// The nodes of the subtree of a node, itself first, in preorder.
    /// O(1) each.
    pub fn subtree(self, node: Node) -> impl Iterator<Item = Node> + use<'file> {
        (node.index()..self.nodes.ends[node.index()] as usize).map(Node::from_index)
    }

    /// How many nodes the statement has.
    #[must_use]
    pub fn node_count(self) -> usize {
        self.nodes.kinds.len()
    }

    /// The text of a name: as written, or the word of a name nobody
    /// wrote.
    #[must_use]
    pub fn text(self, name: Name) -> &'file str {
        if !self.nodes.made_names.is_empty()
            && let Some(word) = self.nodes.made_names.get(&name.0)
        {
            return word;
        }
        self.text_at(self.nodes.texts[name.0.index()])
    }

    /// A literal as written: the digits of a number or of a float, a
    /// string with its quotes and escapes.
    #[must_use]
    pub fn digits(self, literal: Literal) -> &'file str {
        self.text_at(self.nodes.texts[literal.0.index()])
    }

    /// The value of a number: whether it is below zero, and the words of
    /// its magnitude. O(its digits).
    #[must_use]
    pub fn number(self, literal: Literal) -> (bool, Vec<u32>) {
        syntax::number_value(self.digits(literal))
    }

    /// The bytes a string stands for. O(its length).
    #[must_use]
    pub fn bytes(self, literal: Literal) -> Vec<u8> {
        syntax::string_bytes(self.digits(literal))
    }

    /// Where the statement and its parts were written, which only what
    /// reports reads.
    #[must_use]
    pub fn origin(self) -> Origin<'file> {
        Origin { statement: self }
    }

    fn text_at(self, (start, end): (u32, u32)) -> &'file str {
        &self.text[start as usize..end as usize]
    }

    pub(crate) fn bytes_of_text(self, text: Text) -> Range<u32> {
        let (start, end) = self.nodes.texts[text.index()];
        start..end
    }
}

/// The children of a node not yet walked. The next one is found in O(1).
#[derive(Clone, Copy)]
pub struct Children<'file> {
    nodes: &'file Nodes,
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
        self.next = self.nodes.ends[self.next as usize];
        Some(node)
    }
}
