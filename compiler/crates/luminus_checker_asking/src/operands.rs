//! An operand of a call the checker writes: what each form of the
//! language hands the rule of a call, and what the search for tokens
//! hands a move.
//!
//! Cost: none; it is data.

use luminus_abstract_syntax::Node;
use luminus_rules::{Typed, Value};

/// An operand of a call the checker writes for a form of the language,
/// as an operator or a literal (`luminus_checker`, `operation.rs`, `luminus_checker`, `literals.rs`).
pub enum Operand {
    /// A part of the source, walked against the type of its binder.
    Node(Node),
    /// A part walked apart, to find its type or as a term the checker
    /// wrote for it, with the node it is blamed at: its events stand
    /// where the call takes it.
    Walked { node: Node, part: Typed },
    /// No part: the binder is left out, as a call that does not give it
    /// leaves it, at the node it is blamed at.
    LeftOut(Node),
    /// A value the checker wrote, written back where the binder that
    /// takes it stands and at its type (`Check::written_operand`), with
    /// the node it is blamed at.
    Value { node: Node, value: Value },
    /// The tuple of values the checker read, at the type of the binder,
    /// with the node it is blamed at: the opened parts a loop's call gives
    /// (`heads.rs`).
    Values { node: Node, values: Vec<Value> },
}

impl Operand {
    /// The node of the source it stands for.
    pub fn node(&self) -> Node {
        match self {
            Self::Node(node)
            | Self::Walked { node, .. }
            | Self::LeftOut(node)
            | Self::Value { node, .. }
            | Self::Values { node, .. } => *node,
        }
    }
}
