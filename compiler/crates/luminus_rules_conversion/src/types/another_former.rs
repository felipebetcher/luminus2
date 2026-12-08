//! Whether a type has another former than one asked at every value of
//! what it waits on (`language/tokens.md`, The search: "neither does one
//! whose argument is a `match` that waits, every branch of which has
//! another former"), a property of the walk of a type (`walk.rs`).
//!
//! A `type` or a declared former at its head is the one asked or another;
//! a tuple type, a sort, a function type and a row are another. A `match`
//! that waits is read by its branches, each under the refinement of its
//! scrutinee, as rule 5 of Rules reads it (`walk.rs`, `walk_branches`):
//! it has another former where each branch has. A branch that is the same
//! `match` again is not followed, and what waits on a variable, a member
//! declared ahead and what is no type may be the one asked.
//!
//! Time: that of the walk, one visit of each branch of each `match` met,
//! with no memo: the answer is of the former asked. Space: the stack of
//! what is being read.

use crate::layer::Converting;
use crate::rules_only::WalkForRules;
use crate::types::walk::{Asked, Kept, Part, Property, Shape};
use crate::value::{Global, Value};
use luminus_rules_block_in_work::run::Rule;

/// The property of the walk: whether the type may have the former asked
/// at its head.
struct MayBe {
    asked: Global,
}

impl<'s> Property<'s> for MayBe {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Former
    }

    // A `match` of no branch, a branch not followed and what is read as
    // waiting may be the former asked.
    fn assumed(&self) -> bool {
        true
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        _: Value,
        shape: Shape,
    ) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Former(node) | Shape::Declared(node, _) => {
                Some(check.machine.same_global(node.global(), self.asked))
            }
            Shape::Sort | Shape::Function(_) | Shape::Row | Shape::Tuple(_) => Some(false),
            Shape::Ahead(_) | Shape::Waiting | Shape::Unknown(_) => Some(true),
            Shape::Branches(_) => None,
        })
    }

    // The head alone is read: no part.
    fn enters(&self, _: &Part) -> bool {
        false
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, _: bool) -> Option<Kept> {
        None
    }

    fn unkept(&self, _: Kept, _: Value) -> Option<bool> {
        None
    }
}

impl<'s> Converting<'_, 's> {
    /// Whether `type_` has another former than the one at the head of
    /// `asked` at every value of what it waits on. False where `asked`
    /// has no former at its head, and where `type_` is no type.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn another_former(&mut self, type_: Value, asked: Value) -> Rule<bool> {
        let asked = self.weak_head(asked)?.as_it_stands_or_fault()?;
        let Some(asked) = asked.member_applied(self.machine.region()) else {
            return Ok(false);
        };
        let mut property = MayBe {
            asked: asked.global(),
        };
        match self.forgetting_made(|check| check.walk(&mut property, type_)) {
            Ok(may) => Ok(!may),
            Err(luminus_rules_block_in_work::run::Refusal::Wrong(
                luminus_rules_block_in_work::run::Wrong::NotAType,
            )) => Ok(false),
            Err(refusal) => Err(refusal),
        }
    }
}
