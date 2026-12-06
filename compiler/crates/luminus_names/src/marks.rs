//! What the prefixes at the head of a node say (`language/theory.md`,
//! Where marks are written), read in one place.
//!
//! A mark means another thing by what it stands before: before `Type` it
//! is the class of a sort, before `function` (`ghost`, `tracked`) the
//! kind the function states, before a `type` the class the `type`
//! states, and before any other type the class of the binder or the
//! statement whose type it heads. `constant` before a type makes the
//! binder a key, and before a value asks the checker to compute it. A
//! mark before a type anywhere else is that type where the class of the
//! type holds a value as the mark does (`Check::mark_inside`, the rule), and LUS2018 otherwise. Each
//! reader asks `marking` and branches on its answer, so no two readers
//! can take one mark for two things.
//!
//! Time and space: O(1).

use luminus_reduced::{FunctionWritten, Mark, Marked, Node, Statement};
use luminus_rules::MarkInside;
use luminus_rules::terms::{Class, Kind};

/// What the prefixes at the head of a node say. Not `Copy`: a mark that
/// stands inside a type is a `MarkInside`, which one rule takes.
#[derive(PartialEq, Eq, Debug)]
pub enum Marking {
    /// No prefix: the node itself.
    Plain,
    /// `m Type`: the class of a sort, and whether it is written `lowest`;
    /// `constant Type` is `Type`, since a binder whose type is a sort is a
    /// key without the word.
    Sort(Option<Class>, bool, Node),
    /// `ghost function` or `tracked function`: the kind the function or
    /// the function type states.
    Kind(Kind, Node),
    /// `m type { ... }`: the class the `type` states.
    Type(Class, Node),
    /// `constant` alone: a key at the head of the type of a binder or of
    /// a statement, and a value the checker computes elsewhere.
    Constant(Node),
    /// Any other mark, with or without `constant`: the class of the
    /// binder or the statement whose type it heads, which no other place
    /// takes, and inside a type a mark the class of the type owes
    /// (`Check::mark_inside`).
    Holding {
        class: MarkInside,
        constant: bool,
        operand: Node,
    },
}

impl Marking {
    /// The node under the prefixes.
    pub fn operand(&self, node: Node) -> Node {
        match self {
            Self::Plain => node,
            Self::Sort(_, _, operand)
            | Self::Kind(_, operand)
            | Self::Type(_, operand)
            | Self::Constant(operand)
            | Self::Holding { operand, .. } => *operand,
        }
    }

    /// What a binder or a statement whose type is written here holds:
    /// its class, whether it is `constant`, and its type as written.
    pub fn of_binder(self, node: Node) -> (Option<Class>, bool, Node) {
        match self {
            // The mark of a sort and the kind of a function are the
            // type's own, and mark no binder.
            Self::Plain | Self::Sort(Some(_), ..) | Self::Kind(..) => (None, false, node),
            Self::Sort(None, _, operand) => (None, false, operand),
            Self::Type(class, operand) => (Some(class), false, operand),
            Self::Constant(operand) => (None, true, operand),
            Self::Holding {
                class,
                constant,
                operand,
            } => (Some(class.class()), constant, operand),
        }
    }
}

/// What the prefixes at the head of `node` say.
// tidy(decides marked): the one reader of what the prefixes at the head of a node say
pub fn marking(statement: Statement<'_>, node: Node) -> Marking {
    let Some(Marked {
        mark,
        lowest,
        constant,
        operand,
    }) = statement.expression(node).marked()
    else {
        return Marking::Plain;
    };
    let under = statement.expression(operand);
    let sort = under.is_sort();
    // A `function`, with its body or not: a lambda has no kind written.
    let function = match under.function() {
        Some(FunctionWritten::Function { .. } | FunctionWritten::Type { .. }) => true,
        Some(FunctionWritten::Lambda { .. }) | None => false,
    };
    let type_ = under.inductive_type().is_some();
    match (mark, constant) {
        (Some(mark), false) if sort => Marking::Sort(Some(class_of(mark)), lowest, operand),
        (None, true) if sort => Marking::Sort(None, false, operand),
        (Some(Mark::Ghost), false) if function => Marking::Kind(Kind::Erased, operand),
        (Some(Mark::Tracked), false) if function => Marking::Kind(Kind::Tracked, operand),
        (Some(mark), false) if type_ => Marking::Type(class_of(mark), operand),
        (None, _) => Marking::Constant(operand),
        (Some(mark), constant) => Marking::Holding {
            class: MarkInside::read(class_of(mark)),
            constant,
            operand,
        },
    }
}

pub(crate) fn class_of(mark: Mark) -> Class {
    match mark {
        Mark::Free => Class::Free,
        Mark::Linear => Class::Linear,
        Mark::Ghost => Class::Ghost,
        Mark::Tracked => Class::Tracked,
        Mark::Proposition => Class::Proposition,
    }
}
