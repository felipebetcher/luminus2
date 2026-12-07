//! When two values of a `type` are one (`language/theory.md`, Conversion
//! and equality, Quotients): the one place that says it.
//!
//! The values of a `type` are built by its constructors. Of most, two
//! values are one exactly where one constructor builds them of equal
//! fields: the constructors are injective and disjoint, as in the free
//! inductive types of CIC. A quotient is not so: two classes are one
//! where their values are related, so `.Class` is not injective, and no
//! rule may read two equal classes as holding equal values.
//!
//! Every rule that takes two values of a `type` apart by their
//! constructors, or tells two apart by them, reads first how its values
//! are one, here, and holds `ByConstructors` to go on: unification of
//! indices (`unify.rs`), the row of an `Equal` of two values
//! (`equality.rs`), eta (`telescope.rs`, `record`), the count of the
//! values of a type by its constructors (`depth.rs`). `ByConstructors`
//! has no public maker, so a rule that takes values apart is written
//! with it in hand. The quotient's role is read here and nowhere else
//! in the rules (`luminus_tidy`, `decides`), so a rule added for a
//! `type` cannot forget it.
//!
//! What the equality of two applications of one former holds follows:
//! the equality of the types of the fields of each constructor, of the
//! equations of the indices it holds, and, where the values are one by
//! a relation, of the two relations (`equality.rs`, Two types of one
//! shape).
//!
//! Time and space: O(1), one lookup of the name the rules know.

use crate::rules_only::KnownForRules;
use luminus_rules_block_in_work::run::Rule;
use luminus_terms::{Declaration, Known, Target};

use crate::value::Value;

use crate::layer::Converting;
use crate::value::Global;

/// Evidence that two values of a type are one exactly where one
/// constructor builds them of equal fields. Only `values_of` makes one.
#[derive(Clone, Copy, Debug)]
pub struct ByConstructors {
    _made_here: (),
}

/// Two values of a quotient are one where `Equivalent` of their values
/// holds at its relation: the member that plays `Equivalent`, read
/// beside the quotient.
#[derive(Clone, Copy, Debug)]
pub struct ByRelation {
    pub(crate) equivalent: Target,
}

/// How two values of a type are one.
#[derive(Clone, Copy, Debug)]
pub enum ValuesOf {
    ByConstructors(ByConstructors),
    ByRelation(ByRelation),
}

impl ValuesOf {
    /// The evidence that values are one by their constructors, where they
    /// are.
    #[must_use]
    pub fn by_constructors(self) -> Option<ByConstructors> {
        match self {
            Self::ByConstructors(evidence) => Some(evidence),
            Self::ByRelation(_) => None,
        }
    }
}

impl ByConstructors {
    /// A tuple is one with another where its fields are.
    #[must_use]
    pub(crate) fn of_a_tuple() -> Self {
        Self { _made_here: () }
    }
}

/// How two values of a type are one, as the rows of `Equal` read the
/// type in their order (`equality.rs`, `row_by_head`): every two are one
/// at a proposition, the first row, whatever builds them; at a `type`
/// that is no proposition, as its former says (`values_of`).
#[derive(Clone, Copy, Debug)]
pub enum ValuesAt {
    /// A proposition: its `Equal` is `Unit`, so which constructor built a
    /// value, and of what, tells no two apart.
    One,
    /// A `type` at its arguments that is no proposition.
    Former(ValuesOf),
}

impl<'s> Converting<'_, 's> {
    /// How two values of a type are one (`ValuesAt`); none for a type
    /// that is neither a proposition nor a `type` at its arguments. A
    /// proposer that takes values apart, or tells them apart, by their
    /// constructors builds that from this answer, so it takes apart
    /// nothing the rows of `Equal` do not. O(the class of the type, kept
    /// in its memo).
    ///
    /// # Errors
    ///
    /// The unknown the head of the type waits on, and the bound of the
    /// check.
    pub fn values_at(&mut self, type_: Value) -> Rule<Option<ValuesAt>> {
        let settled = self.settled_head(type_)?;
        if self.is_proposition(settled.value())? {
            return Ok(Some(ValuesAt::One));
        }
        let Some(node) = settled.member_applied(self.machine.region()) else {
            return Ok(None);
        };
        Ok(match self.machine.declaration(self.writer, node.global()) {
            Some(Declaration::Former { .. }) => {
                Some(ValuesAt::Former(self.values_of(node.global())))
            }
            _ => None,
        })
    }
}

/// What of `values_of.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait ValuesOfForRules<'s> {
    /// How two values of the `type` of a former are one. O(1).
    fn values_of(&self, former: Global) -> ValuesOf;
}

impl<'s> ValuesOfForRules<'s> for Converting<'_, 's> {
    // tidy(decides known_quotient): the one answer: how two values of a `type` are one
    fn values_of(&self, former: Global) -> ValuesOf {
        match self.known_name(former) {
            Some(Known::Quotient { equivalent }) => ValuesOf::ByRelation(ByRelation { equivalent }),
            _ => ValuesOf::ByConstructors(ByConstructors { _made_here: () }),
        }
    }
}
