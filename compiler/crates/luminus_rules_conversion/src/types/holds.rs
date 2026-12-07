//! What a value of a type holds, read through the walk of a type
//! (`walk.rs`): a code address, a declared former the rules look for
//! (`Sought`), or a function type that runs with what is chosen at
//! compile time. Each is a `Property` whose answer holds where a part
//! holds it, joined by "or", and assumes nothing of a cycle.
//!
//! Cost: that of the walk, each answer kept in its memo.

use crate::rules_only::CheckedForRules;
use crate::rules_only::KindsForRules;
use luminus_rules_block_in_work::run::Rule;
use luminus_terms::{Class, Polarity};

use crate::layer::Converting;
use crate::types::walk::{Asked, Kept, Part, Property, Shape, Sought};
use crate::value::Value;

/// Whether a value of a type may hold a code address
/// (`language/compilation.md`, Declared functions): a function type that
/// runs is one, and a field, or a `contained` argument of a declared former,
/// held other than `ghost` holds what its type holds. A type that waits
/// holds none: the call that gives it a function is itself no term where
/// the function is not known.
pub struct HoldsCode;

impl<'s> Property<'s> for HoldsCode {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Code
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        _: Value,
        shape: Shape,
    ) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.machine.region()[closure];
                Some(check.kind_read(node)? == luminus_terms::Kind::Runs)
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part) -> bool {
        part.polarity == Polarity::Contained && part.mark != Some(Class::Ghost)
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// Whether a value of a type holds a declared former: the type is one,
/// or a field, or a `contained` argument of a declared former, holds one.
pub struct Holds(pub Sought);

impl<'s> Property<'s> for Holds {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Holds(self.0)
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Declared(..)
                if check.known_head(type_)?
                    == Some(match self.0 {
                        Sought::Frame => luminus_terms::Known::Frame,
                        Sought::Opened => luminus_terms::Known::Opened,
                    }) =>
            {
                Some(true)
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part) -> bool {
        part.polarity == Polarity::Contained
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}

/// Whether a value of a type holds a function type that runs with what is
/// chosen at compile time, a key or a binder whose type is a sort or a
/// family of types (`language/values.md`, What is chosen at compile
/// time): such a function has no value in the program. A field, or a
/// `contained` argument of a declared former, held other than `ghost` holds
/// what its type holds. A type that waits holds none here; the rules
/// read it again where its kind is stated.
pub struct HoldsChosen;

impl<'s> Property<'s> for HoldsChosen {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::Chosen
    }

    fn assumed(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        _: Value,
        shape: Shape,
    ) -> Rule<Option<bool>> {
        Ok(match shape {
            Shape::Function(closure) => {
                let node = check.machine.region()[closure];
                Some(
                    check.kind_read(node)? == luminus_terms::Kind::Runs
                        && check.chooses_at_compile_time(closure)?,
                )
            }
            Shape::Tuple(_) | Shape::Former(_) | Shape::Declared(..) => None,
            Shape::Sort
            | Shape::Row
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting
            | Shape::Unknown(_) => Some(false),
        })
    }

    fn enters(&self, part: &Part) -> bool {
        part.polarity == Polarity::Contained && part.mark != Some(Class::Ghost)
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole || part
    }

    fn settled(&self, answer: bool) -> bool {
        answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept, _: Value) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}
