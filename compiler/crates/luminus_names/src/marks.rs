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

use luminus_reduced::{Expression, Mark, Node, Statement};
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
pub fn marking(statement: Statement<'_>, node: Node) -> Marking {
    let Expression::Marked {
        mark,
        lowest,
        constant,
        operand,
    } = statement.expression(node)
    else {
        return Marking::Plain;
    };
    let under = statement.expression(operand);
    match (mark, constant, under) {
        (Some(mark), false, Expression::Sort) => {
            Marking::Sort(Some(class_of(mark)), lowest, operand)
        }
        (None, true, Expression::Sort) => Marking::Sort(None, false, operand),
        (
            Some(Mark::Ghost),
            false,
            Expression::Function { .. } | Expression::FunctionType { .. },
        ) => Marking::Kind(Kind::Erased, operand),
        (
            Some(Mark::Tracked),
            false,
            Expression::Function { .. } | Expression::FunctionType { .. },
        ) => Marking::Kind(Kind::Tracked, operand),
        (Some(mark), false, Expression::Type { .. }) => Marking::Type(class_of(mark), operand),
        (None, _, _) => Marking::Constant(operand),
        (Some(mark), constant, _) => Marking::Holding {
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
