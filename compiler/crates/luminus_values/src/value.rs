//! Values: what a value is, how it stands at its head, and the view of
//! it as it stands.
//!
//! A value is 8 bytes: what it is and the index of its node in a table of
//! the region; a sort holds its class and its level in place. A table holds
//! the nodes of one kind, so nothing is decoded. The node of an unknown
//! holds a value of the type of unknowns of whoever runs the rules: in the
//! rules that type has no value, so no such node is ever made and every
//! branch that reads one is dead by type.
//!
//! **Unknowns.** An unknown belongs to the binders it was made under and
//! is applied to nothing: its value is the unknown and the environment it
//! is read in, cut to those binders, and its solution is a term that is
//! evaluated there. Making one is O(1) whatever the scope, since the
//! environment is a frame that exists.
//!
//! A local is made once and never used again for another variable, which
//! is what lets an answer about two values be kept (`convert`).
//!
//! The nodes are in `nodes.rs`, the environments and the readings of
//! blocks in `environment.rs`, the region that holds them in
//! `region.rs`, and what a reading read in `readings.rs`.
//!
//! Time: O(1) for each question of a value's head.

use crate::levels::Found;
use luminus_terms::Class;

pub use crate::environment::*;
pub use crate::nodes::*;
pub use crate::readings::*;
pub use crate::region::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
// tidy(asked_whole): a question of `Settled`, or of `AsItStands`
pub enum Value {
    Sort(Option<Class>, Found),
    FunctionType(Closure),
    Function(Closure),
    Rigid(Rigid),
    TupleType(Closure),
    Tuple(Tuple),
    /// A constructor at its arguments: the parameters of its type, then
    /// its fields (`ConstructedNode`).
    Constructed(Constructed),
    Local(Local),
    Unknown(Flexible),
    Neutral(Neutral),
    Suspended(Suspended),
    /// A type no term wrote: the binders a row of an `Equal` is over,
    /// then an equality (`equality.rs`, `RowNode::Over`).
    Over(Over),
    /// A number in binary or the values of a list (Literals).
    Literal(Literal),
}

const _: () = assert!(size_of::<Value>() == 8);

/// How a value stands at its head (`Value::blocking`): what may still
/// open it, as Agda splits a term blocked from one not blocked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Blocking {
    /// Its head is what it is under every refinement and every solution:
    /// a sort, a type, a function, a tuple, a member applied, a number.
    Whole,
    /// A variable, or a neutral: it waits on a variable, or on the
    /// unknown at its head (`State::flexible` tells which).
    OnAVariable(StuckOn),
    /// An unknown alone, not solved where it was read.
    OnAnUnknown,
    /// A value not forced yet (`Value::Suspended`).
    Suspended,
}

/// A value that waits on a variable (`Blocking::OnAVariable`): the
/// variable alone, or a neutral, a head with what takes it apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StuckOn {
    Local(Local),
    Neutral(Neutral),
}

impl Value {
    /// Whether an answer about the value is worth keeping: it has a node,
    /// so comparing it may cost more than looking the answer up.
    pub fn has_node(&self) -> bool {
        match self {
            Self::FunctionType(_)
            | Self::Function(_)
            | Self::Rigid(_)
            | Self::Constructed(_)
            | Self::TupleType(_)
            | Self::Tuple(_)
            | Self::Neutral(_)
            | Self::Over(_)
            | Self::Literal(_) => true,
            Self::Sort(..) | Self::Local(_) | Self::Unknown(_) | Self::Suspended(_) => false,
        }
    }

    /// How the value stands at its head: whole, or waiting on a variable,
    /// on an unknown or on being forced. A reader that splits values by
    /// what may still open them asks here, and names each group. O(1).
    #[must_use]
    pub fn blocking(self) -> Blocking {
        match self {
            Self::Local(local) => Blocking::OnAVariable(StuckOn::Local(local)),
            Self::Neutral(neutral) => Blocking::OnAVariable(StuckOn::Neutral(neutral)),
            Self::Unknown(_) => Blocking::OnAnUnknown,
            Self::Suspended(_) => Blocking::Suspended,
            Self::Sort(..)
            | Self::FunctionType(_)
            | Self::Function(_)
            | Self::Rigid(_)
            | Self::TupleType(_)
            | Self::Tuple(_)
            | Self::Constructed(_)
            | Self::Over(_)
            | Self::Literal(_) => Blocking::Whole,
        }
    }

    /// The value read as it stands, its head not opened: the one door to
    /// the questions of its head (`AsItStands`) for a reader that means
    /// the value as it is now, a printer, a quote, the machine, or a
    /// heuristic of a search. A rule that reads the head of a type asks
    /// `Settled` (`luminus_conversion`, `weak_head.rs`), whose head is no
    /// unknown. O(1).
    #[must_use]
    pub fn as_it_stands(self) -> AsItStands {
        AsItStands(self)
    }
}

/// A value read as it stands: the questions of its head, each one
/// `match` that names every variant, which answer "no" for an unknown and
/// for a neutral stuck on one as for any other value that is not what
/// they ask. Its one maker is `Value::as_it_stands`, a name longer than
/// the path of a rule (`Settled`), and every reader of it outside this
/// crate is marked with its reason (`luminus_tidy`,
/// `as_it_stands`).
#[derive(Clone, Copy, Debug)]
pub struct AsItStands(Value);

impl AsItStands {
    /// The value read.
    #[must_use]
    pub fn value(self) -> Value {
        self.0
    }

    /// Whether the value is a type by its form: a function type, a tuple
    /// type or a row type, which is a type whatever it reads, with no
    /// sort to ask of it. O(1).
    #[must_use]
    pub fn type_by_its_form(self) -> bool {
        match self.0 {
            Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_) => true,
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Literal(_) => false,
        }
    }

    /// The local a value is: a variable, or a name bound to a value.
    /// None for any other value, an unknown among them. O(1).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        match self.0 {
            Value::Local(local) => Some(local),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The neutral a value is: a head that waits, with what takes it
    /// apart. None for any other value, an unknown alone among them. A
    /// view of the value as it stands. O(1).
    #[must_use]
    pub fn neutral(self) -> Option<Neutral> {
        match self.0 {
            Value::Neutral(neutral) => Some(neutral),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The parts of a sort, its class and its level, where the value is
    /// one. None for any other value. O(1).
    #[must_use]
    pub fn sort_parts(self) -> Option<(Option<Class>, Found)> {
        match self.0 {
            Value::Sort(class, level) => Some((class, level)),
            Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The binders and the result of a function type, where the value is
    /// one: a row type over binders (`Over`) is not. O(1).
    #[must_use]
    pub fn function_type(self) -> Option<Closure> {
        match self.0 {
            Value::FunctionType(closure) => Some(closure),
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The closure of a function, where the value is one. O(1).
    #[must_use]
    pub fn function(self) -> Option<Closure> {
        match self.0 {
            Value::Function(closure) => Some(closure),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The fields of a tuple, where the value is one. O(1).
    #[must_use]
    pub fn tuple(self) -> Option<Tuple> {
        match self.0 {
            Value::Tuple(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A member at its arguments that is no constructor applied, where the value is one: a former, or a member declared with no body. O(1).
    #[must_use]
    pub fn rigid(self) -> Option<Rigid> {
        match self.0 {
            Value::Rigid(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A literal, where the value is one: a number or a list. O(1).
    #[must_use]
    pub fn literal(self) -> Option<Literal> {
        match self.0 {
            Value::Literal(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_) => None,
        }
    }

    /// The equality of two types of one shape, where the value is one. O(1).
    #[must_use]
    pub fn over(self) -> Option<Over> {
        match self.0 {
            Value::Over(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Literal(_) => None,
        }
    }

    /// The unknown the value is, where it is one not solved yet, read in its environment. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<Flexible> {
        match self.0 {
            Value::Unknown(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A term in an environment not forced yet, where the value is one. O(1).
    #[must_use]
    pub fn suspended(self) -> Option<Suspended> {
        match self.0 {
            Value::Suspended(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The fields of a tuple type, where the value is one. O(1).
    #[must_use]
    pub fn tuple_type(self) -> Option<Closure> {
        match self.0 {
            Value::TupleType(closure) => Some(closure),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The member a value applies, with its arguments, where the value is
    /// a member at its arguments or alone that is no constructor applied:
    /// a former, a member declared with no body, or a constructor that
    /// takes binders alone. None for any other value. The head of a type
    /// and a call of a member with no body are read here; a reader of a
    /// constructor asks `State::constructor_applied`, `constructor_of` or
    /// `taken`. O(1).
    #[must_use]
    pub fn member_applied(self, region: &Region) -> Option<RigidNode> {
        match self.0 {
            Value::Rigid(rigid) => Some(region.rigids[rigid.0]),
            Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The constructor a value is written with as it stands: none for a
    /// number or a list, which a reader that takes them for their
    /// constructor asks of `State::constructor_of`, and none for any value
    /// of no constructor. O(1).
    #[must_use]
    pub fn constructor_applied(self, region: &Region) -> Option<ConstructedNode> {
        match self.0 {
            Value::Constructed(constructed) => Some(region.constructeds[constructed.0]),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The member a value applies, with its arguments, of every kind of
    /// member: a former, a member declared with no body, or a
    /// constructor. None for any other value. For a reader that reads
    /// every member applied alike, as one that writes the value again or
    /// walks its parts; a reader of one kind asks its own question. O(1).
    #[must_use]
    pub fn application(self, region: &Region) -> Option<RigidNode> {
        match self.0 {
            Value::Rigid(rigid) => Some(region.rigids[rigid.0]),
            Value::Constructed(constructed) => Some(region.constructeds[constructed.0].as_member()),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }
}

/// Two values a comparison found one: the left one to fit the right one,
/// where `fit`, and to be it otherwise. The key is directed, and a fit is
/// another key than a conversion, so no answer follows which side was
/// written first.
pub type Pair = (Value, Value, bool);
