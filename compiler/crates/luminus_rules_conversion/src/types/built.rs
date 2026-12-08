//! Whether a value of a type can be built (`language/theory.md`, Rules,
//! rule 5), a property of the walk of a type (`walk.rs`).
//!
//! A constructor is never built where a field of it, of any mark, is of a
//! type no constructor of which can be built; a `type` of no constructor
//! has none. A `type` is so a sum of products: its constructors joined by
//! "either" (`Property::either`), the fields of each by "and". Only the
//! declared constructors of the head are read, at the parameters the
//! type gives and never at its indices. Any other type at its head can
//! be built: a sort, a function type, a row, a declared former, whose
//! values come from no constructor. A type that waits on a variable is
//! not known (`Waits`), and so is a member of the block declared ahead,
//! and a `match` that waits whose branches answer apart. A member of
//! the block declared ahead, and a definition of it whose cycle is not
//! whole, are given later: an answer that read one is the least so far
//! (`Least`), and whoever reads it asks again where the block ends.
//! The fields a walk binds are values whoever builds the type chooses
//! (`each_field`): a type that waits on them alone can be built, and a
//! `match` on one is each of its branches (`walk.rs`).
//!
//! The answers are Kleene's three values, `Never < Waits < Yes`: "and" is
//! the least, "either" the greatest. A `type` met again inside its own
//! reading is `Never`, the least fixed point: what can be built is what
//! a finite value builds. One pass finds it, though each `type` is read once under the assumption
//! of those around it: a Kleene function that gives `Yes` at `Waits`
//! gives it at `Never`, and one that gives `Never` at `Never` has that
//! as its least fixed point, so the one value tried is the answer.
//!
//! Time: that of the walk, one visit of each field of each `type`
//! value, kept in the memo; `constructors_built` reads the fields of one
//! `type` again, each field's type from the memo. Space: the answers.

use crate::layer::Converting;
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::WalkForRules;
use crate::types::walk::{Asked, Kept, Part, Property, Shape};
use crate::value::{Mention, RigidNode, Value};
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::{ConstructorNumber, Polarity};

/// Whether a value of a type can be built.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Built {
    /// No value of it is ever built.
    Never,
    /// It waits on a variable.
    Waits,
    /// A value of it can be built.
    Yes,
}

/// The property of the walk.
struct CanBeBuilt;

impl<'s> Property<'s> for CanBeBuilt {
    type Answer = Built;

    fn asked(&self) -> Asked {
        Asked::Built
    }

    fn assumed(&self) -> Built {
        Built::Yes
    }

    fn cycle(&self, _: &mut Converting<'_, 's>, _: RigidNode) -> Result<Built, Wrong> {
        Ok(Built::Never)
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<Built>> {
        Ok(match shape {
            Shape::Unknown(unknown) => return Err(Refusal::Stuck(unknown)),
            Shape::Sort | Shape::Function(_) | Shape::Row | Shape::Declared(..) => Some(Built::Yes),
            Shape::Former(node) => check
                .machine
                .constructor_mentions(check.writer, node.mention())
                .is_empty()
                .then_some(Built::Never),
            Shape::Ahead(node) => {
                check.known_by_type_alone(node.global());
                Some(Built::Waits)
            }
            // What waits only on values whoever builds the type chooses
            // is never shown to have no value, and nothing decides it.
            Shape::Waiting if check.names_only_chosen(type_)? => Some(Built::Yes),
            Shape::Waiting => {
                check.waits_on_own(type_)?;
                Some(Built::Waits)
            }
            Shape::Tuple(_) | Shape::Branches(_) => None,
        })
    }

    // The fields of a tuple type and of each constructor, of any mark.
    fn enters(&self, part: &Part) -> bool {
        part.polarity == Polarity::Contained
    }

    fn join(&self, whole: Built, part: Built) -> Built {
        whole.min(part)
    }

    fn either(&self, one: Built, other: Built) -> Built {
        one.max(other)
    }

    fn across(&self, one: Built, other: Built) -> Built {
        if one == other { one } else { Built::Waits }
    }

    // "And" is settled at `Never` and "either" at `Yes`: the driver asks
    // one question of both, so it reads every field.
    fn settled(&self, _: Built) -> bool {
        false
    }

    fn kept(&self, answer: Built) -> Option<Kept> {
        Some(Kept::Built(answer))
    }

    fn unkept(&self, kept: Kept, _: Value) -> Option<Built> {
        match kept {
            Kept::Built(answer) => Some(answer),
            Kept::Holds(_) | Kept::Class(_) => None,
        }
    }

    // Two types that each wait on a variable need not answer alike at an
    // instance.
    fn by_answer(&self, answer: Built) -> bool {
        answer != Built::Waits
    }
}

impl<'s> Converting<'_, 's> {
    /// Whether a value of a type can be built.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, `NotAType`, and the bound of the
    /// check.
    pub fn built(&mut self, type_: Value) -> Rule<Built> {
        self.walk(&mut CanBeBuilt, type_)
    }
}

/// What of `built.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait BuiltForRules<'s> {
    /// Whether each constructor of a `type` at its arguments can be
    /// built, in order (`constructor_built`).
    ///
    /// # Errors
    ///
    /// The unknown a field's type waits on, and the bound of the check.
    fn constructors_built(&mut self, node: RigidNode) -> Rule<Vec<Built>>;
    /// Whether the constructor of that number of a `type` at its
    /// arguments can be built: the least of what its fields answer.
    ///
    /// # Errors
    ///
    /// The unknown a field's type waits on, and the bound of the check.
    fn constructor_built(
        &mut self,
        node: RigidNode,
        number: ConstructorNumber,
        constructor: Mention,
    ) -> Rule<Built>;
}

impl<'s> BuiltForRules<'s> for Converting<'_, 's> {
    fn constructors_built(&mut self, node: RigidNode) -> Rule<Vec<Built>> {
        let constructors = self
            .machine
            .constructor_mentions(self.writer, node.mention());
        let mut built = Vec::with_capacity(constructors.len());
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            built.push(self.constructor_built(node, number, constructor)?);
        }
        Ok(built)
    }

    fn constructor_built(
        &mut self,
        node: RigidNode,
        number: ConstructorNumber,
        constructor: Mention,
    ) -> Rule<Built> {
        let mut product = Built::Yes;
        if let (Some(telescope), _) = self.fields_of(node, constructor)? {
            let of = Some((node.global(), number));
            self.each_field(telescope, of, &mut |check, part| {
                product = product.min(check.built(part.type_)?);
                Ok(product == Built::Never)
            })?;
        }
        Ok(product)
    }
}
