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
//! **One list of forms.** The forms of a value are one generic enum,
//! `ValueForm`, over what an unknown and a value not forced hold. A value
//! read as it stands is it at `Flexible` and `Suspended`; the head of a
//! settled value (`luminus_rules_conversion`, `SettledHead`) is it at `Never`,
//! where neither can be written. Its questions are written once, for
//! every instance, and `Value::without_a_wait` and `ValueForm::value` are
//! the one narrowing and the one widening.
//!
//! **The door.** `Value` is a struct whose form is private to this
//! module. Outside it a value is built by a maker of its form
//! (`Value::local`) or `Value::from`, and read through
//! `Value::as_it_stands`, which settles nothing, or, in the rules, through
//! `Settled`, which waits, or through `Value::as_it_stands_or_fault`,
//! for a reader no unknown reaches, which refuses one. So above this
//! crate every read of a value's head is one of the three, and the tidy
//! lists each reader of the first with its reason (`luminus_tidy`,
//! `as_it_stands`). The makers of a form
//! whose handle only the region makes and nothing above reads apart (a
//! closure, a tuple, a constructor applied, a literal, a suspension) are
//! the crate's own.
//!
//! The nodes are in `nodes.rs`, the environments and the readings of
//! blocks in `environment.rs`, the region that holds them in
//! `region.rs`, and what a reading read in `readings.rs`.
//!
//! Time: O(1) for each question of a value's head and each maker. The
//! door, the makers and the views are `#[inline]`, so a read through the
//! door compiles to the `match` on the form it names.

use crate::levels::Found;
use luminus_terms::{Class, Never};

pub use crate::environment::*;
pub use crate::nodes::*;
pub use crate::readings::*;
pub use crate::region::*;

/// The forms of a value, written once: a value is one of them, and so
/// are a value read as it stands and the head of a settled value
/// (`luminus_rules_conversion`, `weak_head.rs`), which differ only in what may
/// wait at the head. `Waiting` is what an unknown not solved holds and
/// `Unforced` what a value not forced yet holds: at `Never` a form has
/// neither, and a `match` on it by value has no arm for a wait. A form
/// added is a line here, and every `match` that names each form fails to
/// compile until it answers for it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
// tidy(asked_whole): a question of `ValueForm`, asked of a value as it stands or of a settled one
pub enum ValueForm<Waiting, Unforced> {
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
    Unknown(Waiting),
    Neutral(Neutral),
    Suspended(Unforced),
    /// A type no term wrote: the binders a row of an `Equal` is over,
    /// then an equality (`equality.rs`, `RowNode::Over`), or the tuple
    /// type of the indices of a `type` (`RowNode::Indices`).
    Over(Over),
    /// A number in binary or the values of a list (Literals).
    Literal(Literal),
}

/// A value: any form, an unknown and a value not forced among them. Its
/// form is private to this module. Whoever reads it outside asks
/// `as_it_stands`, which settles nothing, or, in the rules, `Settled`
/// (`luminus_rules_conversion`, `weak_head.rs`), which waits where it must.
/// Whoever builds one names its form through a maker (`Value::local`) or
/// `Value::from`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Value(ValueForm<Flexible, Suspended>);

/// A value read as it stands, its head not opened: its questions answer
/// "no" for an unknown and for a neutral stuck on one as for any other
/// value that is not what they ask. Its one maker outside this crate is
/// `Value::as_it_stands`, and every reader of it above this crate is
/// marked with its reason (`luminus_tidy`, `as_it_stands`). A pattern
/// names its forms through `ValueForm`, the name of the enum.
pub type AsItStands = ValueForm<Flexible, Suspended>;

/// A value prints as its form.
impl std::fmt::Debug for Value {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(formatter)
    }
}

/// A form is a value: the one door in, for whoever names a form as data.
impl From<AsItStands> for Value {
    #[inline]
    fn from(form: AsItStands) -> Self {
        Self(form)
    }
}

/// The makers of a value, one for each form: each is the form, and O(1).
impl Value {
    #[inline]
    #[must_use]
    pub const fn sort_at(class: Option<Class>, level: Found) -> Self {
        Self(ValueForm::Sort(class, level))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn function_type(closure: Closure) -> Self {
        Self(ValueForm::FunctionType(closure))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn function(closure: Closure) -> Self {
        Self(ValueForm::Function(closure))
    }

    #[inline]
    #[must_use]
    pub const fn rigid(rigid: Rigid) -> Self {
        Self(ValueForm::Rigid(rigid))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn tuple_type(closure: Closure) -> Self {
        Self(ValueForm::TupleType(closure))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn tuple(tuple: Tuple) -> Self {
        Self(ValueForm::Tuple(tuple))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn constructed(constructed: Constructed) -> Self {
        Self(ValueForm::Constructed(constructed))
    }

    #[inline]
    #[must_use]
    pub const fn local(local: Local) -> Self {
        Self(ValueForm::Local(local))
    }

    #[inline]
    #[must_use]
    pub const fn unknown(flexible: Flexible) -> Self {
        Self(ValueForm::Unknown(flexible))
    }

    #[inline]
    #[must_use]
    pub const fn neutral(neutral: Neutral) -> Self {
        Self(ValueForm::Neutral(neutral))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn suspended(suspended: Suspended) -> Self {
        Self(ValueForm::Suspended(suspended))
    }

    #[inline]
    #[must_use]
    pub const fn over(over: Over) -> Self {
        Self(ValueForm::Over(over))
    }

    #[inline]
    #[must_use]
    pub(crate) const fn literal(literal: Literal) -> Self {
        Self(ValueForm::Literal(literal))
    }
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
    /// A value not forced yet (`ValueForm::Suspended`).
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
        match self.0 {
            ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Neutral(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => true,
            ValueForm::Sort(..)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_) => false,
        }
    }

    /// How the value stands at its head: whole, or waiting on a variable,
    /// on an unknown or on being forced. A reader that splits values by
    /// what may still open them asks here, and names each group. O(1).
    #[must_use]
    pub fn blocking(self) -> Blocking {
        match self.0 {
            ValueForm::Local(local) => Blocking::OnAVariable(StuckOn::Local(local)),
            ValueForm::Neutral(neutral) => Blocking::OnAVariable(StuckOn::Neutral(neutral)),
            ValueForm::Unknown(_) => Blocking::OnAnUnknown,
            ValueForm::Suspended(_) => Blocking::Suspended,
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Constructed(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Blocking::Whole,
        }
    }

    /// The value read as it stands, its head not opened: the one door to
    /// the questions of its head (`AsItStands`) for a reader that means
    /// the value as it is now, a printer, a quote, the machine, or a
    /// heuristic of a search. A rule that reads the head of a type asks
    /// `Settled` (`luminus_rules_conversion`, `weak_head.rs`), whose head is no
    /// unknown. O(1).
    #[inline]
    #[must_use]
    pub const fn as_it_stands(self) -> AsItStands {
        self.0
    }

    /// The value read as it stands, where it is no unknown: for a reader
    /// that is given no unknown by what makes its value, so that "no" of
    /// an unknown, which a later solution could make "yes", is never its
    /// answer. An unknown is a fault where the reader stands
    /// (`Wrong::Malformed`). O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` for an unknown.
    #[inline]
    #[track_caller]
    pub fn as_it_stands_or_fault(self) -> Result<AsItStands, crate::limits::Wrong> {
        if matches!(self.0, ValueForm::Unknown(_)) {
            return Err(crate::limits::Wrong::malformed());
        }
        Ok(self.0)
    }

    /// The form, to be written in place: for the collection alone, which
    /// moves the handle a value holds to where its node now stands. O(1).
    #[inline]
    pub(crate) fn as_it_stands_mut(&mut self) -> &mut AsItStands {
        &mut self.0
    }

    /// The form, where no unknown and no value not forced stands at its
    /// head: what a settled value holds (`weak_head.rs`, `Settled`). None
    /// for an unknown and for a value not forced. O(1).
    #[inline]
    #[must_use]
    pub fn without_a_wait(self) -> Option<ValueForm<Never, Never>> {
        Some(match self.0 {
            ValueForm::Sort(class, level) => ValueForm::Sort(class, level),
            ValueForm::FunctionType(closure) => ValueForm::FunctionType(closure),
            ValueForm::Function(closure) => ValueForm::Function(closure),
            ValueForm::Rigid(rigid) => ValueForm::Rigid(rigid),
            ValueForm::TupleType(closure) => ValueForm::TupleType(closure),
            ValueForm::Tuple(tuple) => ValueForm::Tuple(tuple),
            ValueForm::Constructed(constructed) => ValueForm::Constructed(constructed),
            ValueForm::Local(local) => ValueForm::Local(local),
            ValueForm::Neutral(neutral) => ValueForm::Neutral(neutral),
            ValueForm::Over(over) => ValueForm::Over(over),
            ValueForm::Literal(literal) => ValueForm::Literal(literal),
            ValueForm::Unknown(_) | ValueForm::Suspended(_) => return None,
        })
    }
}

/// A form with no wait at its head is a value.
impl From<ValueForm<Never, Never>> for Value {
    #[inline]
    fn from(form: ValueForm<Never, Never>) -> Self {
        form.value()
    }
}

/// The questions of a form's head. Each is O(1) and `#[inline]`: they
/// are generic, and a generic method shared across crates is otherwise a
/// call into this one.
impl<Waiting, Unforced> ValueForm<Waiting, Unforced> {
    /// The form as a value: the one widening, which a form with no wait
    /// at its head passes through unchanged.
    #[inline]
    #[must_use]
    pub fn value(self) -> Value
    where
        Waiting: Into<Flexible>,
        Unforced: Into<Suspended>,
    {
        Value(match self {
            Self::Sort(class, level) => ValueForm::Sort(class, level),
            Self::FunctionType(closure) => ValueForm::FunctionType(closure),
            Self::Function(closure) => ValueForm::Function(closure),
            Self::Rigid(rigid) => ValueForm::Rigid(rigid),
            Self::TupleType(closure) => ValueForm::TupleType(closure),
            Self::Tuple(tuple) => ValueForm::Tuple(tuple),
            Self::Constructed(constructed) => ValueForm::Constructed(constructed),
            Self::Local(local) => ValueForm::Local(local),
            Self::Unknown(waiting) => ValueForm::Unknown(waiting.into()),
            Self::Neutral(neutral) => ValueForm::Neutral(neutral),
            Self::Suspended(unforced) => ValueForm::Suspended(unforced.into()),
            Self::Over(over) => ValueForm::Over(over),
            Self::Literal(literal) => ValueForm::Literal(literal),
        })
    }

    /// Whether the value is a type by its form: a function type, a tuple
    /// type or a row type, which is a type whatever it reads, with no
    /// sort to ask of it.
    #[inline]
    #[must_use]
    pub fn type_by_its_form(self) -> bool {
        match self {
            Self::FunctionType(_) | Self::TupleType(_) | Self::Over(_) => true,
            Self::Sort(..)
            | Self::Function(_)
            | Self::Rigid(_)
            | Self::Tuple(_)
            | Self::Constructed(_)
            | Self::Local(_)
            | Self::Unknown(_)
            | Self::Neutral(_)
            | Self::Suspended(_)
            | Self::Literal(_) => false,
        }
    }

    /// The parts of a sort, its class and its level, where the value is
    /// one.
    #[inline]
    #[must_use]
    pub fn sort_parts(self) -> Option<(Option<Class>, Found)> {
        if let Self::Sort(class, level) = self {
            Some((class, level))
        } else {
            None
        }
    }

    /// The binders and the result of a function type, where the value is
    /// one: a row type over binders (`Over`) is not.
    #[inline]
    #[must_use]
    pub fn function_type(self) -> Option<Closure> {
        if let Self::FunctionType(closure) = self {
            Some(closure)
        } else {
            None
        }
    }

    /// The closure of a function, where the value is one.
    #[inline]
    #[must_use]
    pub fn function(self) -> Option<Closure> {
        if let Self::Function(closure) = self {
            Some(closure)
        } else {
            None
        }
    }

    /// A member at its arguments that is no constructor applied, where
    /// the value is one: a former, or a member declared with no body.
    #[inline]
    #[must_use]
    pub fn rigid(self) -> Option<Rigid> {
        if let Self::Rigid(rigid) = self {
            Some(rigid)
        } else {
            None
        }
    }

    /// The fields of a tuple type, where the value is one.
    #[inline]
    #[must_use]
    pub fn tuple_type(self) -> Option<Closure> {
        if let Self::TupleType(closure) = self {
            Some(closure)
        } else {
            None
        }
    }

    /// The fields of a tuple, where the value is one.
    #[inline]
    #[must_use]
    pub fn tuple(self) -> Option<Tuple> {
        if let Self::Tuple(tuple) = self {
            Some(tuple)
        } else {
            None
        }
    }

    /// The local a value is: a variable, or a name bound to a value.
    /// None for any other value, an unknown among them.
    #[inline]
    #[must_use]
    pub fn local(self) -> Option<Local> {
        if let Self::Local(local) = self {
            Some(local)
        } else {
            None
        }
    }

    /// The unknown the value is, where it is one not solved yet, read in
    /// its environment.
    #[inline]
    #[must_use]
    pub fn unknown(self) -> Option<Waiting> {
        if let Self::Unknown(waiting) = self {
            Some(waiting)
        } else {
            None
        }
    }

    /// The neutral a value is: a head that waits, with what takes it
    /// apart. None for any other value, an unknown alone among them. Of
    /// a settled value: stuck on a variable, or, forced, a definition not
    /// opened.
    #[inline]
    #[must_use]
    pub fn neutral(self) -> Option<Neutral> {
        if let Self::Neutral(neutral) = self {
            Some(neutral)
        } else {
            None
        }
    }

    /// A term in an environment not forced yet, where the value is one.
    #[inline]
    #[must_use]
    pub fn suspended(self) -> Option<Unforced> {
        if let Self::Suspended(unforced) = self {
            Some(unforced)
        } else {
            None
        }
    }

    /// The equality of two types of one shape, where the value is one.
    #[inline]
    #[must_use]
    pub fn over(self) -> Option<Over> {
        if let Self::Over(over) = self {
            Some(over)
        } else {
            None
        }
    }

    /// A literal, where the value is one: a number or a list.
    #[inline]
    #[must_use]
    pub fn literal(self) -> Option<Literal> {
        if let Self::Literal(literal) = self {
            Some(literal)
        } else {
            None
        }
    }

    /// The member a value applies, with its arguments, where the value is
    /// a member at its arguments or alone that is no constructor applied:
    /// a former, a member declared with no body, or a constructor that
    /// takes binders alone. None for any other value. The head of a type
    /// and a call of a member with no body are read here; a reader of a
    /// constructor asks `State::constructor_applied`, `constructor_of` or
    /// `taken`.
    #[inline]
    #[must_use]
    pub fn member_applied(self, region: &Region) -> Option<RigidNode> {
        self.rigid().map(|rigid| region[rigid])
    }

    /// The constructor a value is written with as it stands: none for a
    /// number or a list, which a reader that takes them for their
    /// constructor asks of `State::constructor_of`, and none for any value
    /// of no constructor.
    #[inline]
    #[must_use]
    pub fn constructor_applied(self, region: &Region) -> Option<ConstructedNode> {
        if let Self::Constructed(constructed) = self {
            Some(region[constructed])
        } else {
            None
        }
    }

    /// The member a value applies, with its arguments, of every kind of
    /// member: a former, a member declared with no body, or a
    /// constructor. None for any other value. For a reader that reads
    /// every member applied alike, as one that writes the value again or
    /// walks its parts; a reader of one kind asks its own question.
    #[inline]
    #[must_use]
    pub fn application(self, region: &Region) -> Option<RigidNode> {
        match self {
            Self::Rigid(rigid) => Some(region[rigid]),
            Self::Constructed(constructed) => Some(region[constructed].as_member()),
            Self::Sort(..)
            | Self::FunctionType(_)
            | Self::Function(_)
            | Self::TupleType(_)
            | Self::Tuple(_)
            | Self::Local(_)
            | Self::Unknown(_)
            | Self::Neutral(_)
            | Self::Suspended(_)
            | Self::Over(_)
            | Self::Literal(_) => None,
        }
    }
}

/// A form with no unknown widens to one that may hold one: there is none
/// to convert.
impl From<Never> for Flexible {
    #[inline]
    fn from(never: Never) -> Self {
        match never {}
    }
}

/// A form with no value not forced widens to one that may hold one.
impl From<Never> for Suspended {
    #[inline]
    fn from(never: Never) -> Self {
        match never {}
    }
}

/// Two values a comparison found one: the left one to fit the right one,
/// where `fit`, and to be it otherwise. The key is directed, and a fit is
/// another key than a conversion, so no answer follows which side was
/// written first.
pub type Pair = (Value, Value, bool);
