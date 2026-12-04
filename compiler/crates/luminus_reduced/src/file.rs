//! A file whose top-level statements are reduced, each when it is first
//! asked for.
//!
//! The file owns its syntax tree, and beside it a cell for each statement,
//! filled once with its nodes (`nodes.rs`) by the first reader that asks
//! for it, on whichever thread: a cell is filled once and read with no
//! lock after. A statement never asked for is never made.
//!
//! Time: a statement asked for the first time, O(its nodes and its texts);
//! after, O(1). Space: the tree, and the nodes of each statement asked for.

use std::sync::OnceLock;

use luminus_syntax::{SyntaxError, SyntaxTree, TextTooLong};

use crate::nodes::Nodes;
use crate::statement::Statement;

/// One file: its syntax tree and its statements, reduced on demand.
pub struct ReducedFile {
    tree: SyntaxTree,
    statements: Vec<OnceLock<Nodes>>,
}

impl ReducedFile {
    /// The file of a tree, with no statement reduced yet. O(the
    /// statements).
    #[must_use]
    pub fn new(tree: SyntaxTree) -> Self {
        let statements = (0..tree.statements().len())
            .map(|_| OnceLock::new())
            .collect();
        Self { tree, statements }
    }

    /// The file of a text. O(its bytes).
    ///
    /// # Errors
    ///
    /// When the text has 2^32 bytes or more.
    pub fn parse(text: String) -> Result<Self, TextTooLong> {
        luminus_syntax::parse(text).map(Self::new)
    }

    /// The syntax tree the statements are made from, which only the
    /// command reads: its text, its lines and its syntax errors.
    #[must_use]
    pub fn tree(&self) -> &SyntaxTree {
        &self.tree
    }

    /// The syntax errors of the file, in the order of the file.
    #[must_use]
    pub fn syntax_errors(&self) -> &[SyntaxError] {
        self.tree.errors()
    }

    /// The text of the file.
    #[must_use]
    pub fn text(&self) -> &str {
        self.tree.text()
    }

    /// How many top-level statements the file has.
    #[must_use]
    pub fn statement_count(&self) -> usize {
        self.statements.len()
    }

    /// The top-level statement at `index`, reduced if it was not yet.
    ///
    /// # Panics
    ///
    /// When the file has no statement at `index`.
    #[must_use]
    pub fn statement(&self, index: usize) -> Statement<'_> {
        let written = self.tree.statement(index);
        Statement {
            nodes: self.statements[index].get_or_init(|| Nodes::reduce(written, self.tree.text())),
            text: self.tree.text(),
            written,
        }
    }

    /// The top-level statements in the order of the file, each reduced as
    /// it is reached.
    pub fn statements(&self) -> impl ExactSizeIterator<Item = Statement<'_>> {
        (0..self.statements.len()).map(|index| self.statement(index))
    }
}
