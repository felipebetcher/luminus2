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
//! and a `match` that waits whose branches answer apart. The fields a
//! walk binds are values whoever builds the type chooses
//! (`each_field`): a type that waits on them alone can be built, and
//! a `match` on one is each of its branches (`walk.rs`).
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

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run};
use crate::rules::value::{Mention, RigidNode, Value};
use crate::rules::walk::{Asked, Kept, Part, Property, Shape};
use luminus_terms::Polarity;

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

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
pub(crate) struct CanBeBuilt;

impl<'s, R: Run<'s>> Property<'s, R> for CanBeBuilt {
    type Answer = Built;

    fn asked(&self) -> Asked {
        Asked::Built
    }

    fn assumed(&self) -> Built {
        Built::Yes
    }

    fn cycle(&self) -> Built {
        Built::Never
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<Built>, R> {
        Ok(match shape {
            Shape::Unknown(unknown) => return Err(Refusal::Stuck(unknown)),
            Shape::Sort | Shape::Function(_) | Shape::Row | Shape::Declared(..) => Some(Built::Yes),
            Shape::Former(node) => check
                .state
                .constructor_mentions(&check.run, node.mention)
                .is_empty()
                .then_some(Built::Never),
            Shape::Ahead(node) => {
                let own = check.state.own(node.global());
                check.not_final(own);
                Some(Built::Waits)
            }
            // What waits only on values whoever builds the type chooses
            // is never shown to have no value, and nothing decides it.
            Shape::Waiting if check.names_only_chosen(type_)? => Some(Built::Yes),
            Shape::Waiting => Some(Built::Waits),
            Shape::Tuple(_) | Shape::Branches(_) => None,
        })
    }

    // The fields of a tuple type and of each constructor, of any mark.
    fn enters(&self, part: &Part<R::Unknown>) -> bool {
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

    fn unkept(&self, kept: Kept) -> Option<Built> {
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

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a value of a type can be built.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, `NotAType`, and the bound of the
    /// check.
    pub fn built(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Built, R> {
        self.walk(&mut CanBeBuilt, type_)
    }

    /// Whether each constructor of a `type` at its arguments can be
    /// built, in order (`constructor_built`).
    ///
    /// # Errors
    ///
    /// The unknown a field's type waits on, and the bound of the check.
    pub(crate) fn constructors_built(&mut self, node: RigidNode) -> Rule<'s, Vec<Built>, R> {
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        let mut built = Vec::with_capacity(constructors.len());
        for (number, constructor) in constructors.into_iter().enumerate() {
            built.push(self.constructor_built(node, number as u32, constructor)?);
        }
        Ok(built)
    }

    /// Whether the constructor of that number of a `type` at its
    /// arguments can be built: the least of what its fields answer.
    ///
    /// # Errors
    ///
    /// The unknown a field's type waits on, and the bound of the check.
    pub(crate) fn constructor_built(
        &mut self,
        node: RigidNode,
        number: u32,
        constructor: Mention,
    ) -> Rule<'s, Built, R> {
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
