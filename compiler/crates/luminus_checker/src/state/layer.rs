//! The layers of the checker. Each folder is a layer, a struct that holds
//! the layer below and the state of its own, and reaches the one below by
//! dereference, so a function of a layer is given its own layer and calls
//! the functions below as its own (`compiler/architecture.md`, The
//! checker). The bottom is the `Checker`: the rules' check and the state
//! the checker keeps over the block (`state/checker.rs`).
//!
//! **Code of a layer above.** A function below that runs code of a layer
//! above, as an attempt, a walk elsewhere or a level that nests, is
//! generic over the layer it is given (`Layer`), and hands the code that
//! layer back; it reaches the bottom through `Layer::checker`. So a layer
//! below names no layer above, and code above is run with all it holds.
//!
//! **An attempt.** Each layer marks, keeps and takes back its own fields
//! (`Layer::mark`), naming each field and how it comes back, so a field
//! added does not compile until its layer says; the mark of a layer is
//! its own with the mark of the layer below. An attempt marks the layer
//! it is given, which is all its code can change. O(the fields of the
//! layers) for a mark, and O(what changed) to take it back.

use luminus_rules::{Typed, Value, Wrong};

use crate::state::checker::Checker;

/// A layer reaches itself and each layer below it: a function below
/// that runs code of a layer above is generic over the layer given, and
/// reaches its own through this.
pub(crate) trait Reaches<L> {
    fn reach(&mut self) -> &mut L;
}

impl<L> Reaches<L> for L {
    fn reach(&mut self) -> &mut L {
        self
    }
}

/// A layer of the checker: it drives the rules, holds the `Checker` at
/// its bottom, and marks its own state with that of the layers below.
pub(crate) trait Layer<'s>: luminus_rules::Driver<'s> + Sized {
    /// Where the layer and those below stood as an attempt began.
    type Mark;

    /// The bottom layer.
    fn checker(&mut self) -> &mut Checker<'s>;

    fn mark(&mut self) -> Self::Mark;

    /// Keeps what was changed since the mark.
    fn keep(&mut self, mark: Self::Mark);

    /// Takes back what was changed since the mark. O(what was changed).
    fn back(&mut self, mark: Self::Mark);

    /// What the layer and those below hold of where the walk stands
    /// that a walk elsewhere does not stand in: the parts in work
    /// (`state/context.rs`) where they are `Apart`, and what the walk
    /// hands the next part it walks.
    type Aside;

    /// Sets aside what the walk elsewhere does not stand in
    /// (`checker::elsewhere`). O(the layers).
    fn set_aside(&mut self, parts: crate::state::checker::Parts) -> Self::Aside;

    /// Brings back what was set aside.
    fn bring_back(&mut self, aside: Self::Aside);

    /// The stack the walks of the check grow.
    fn growing_stack(&mut self) -> &mut luminus_structures::GrowingStack;

    /// The value of a part the checker computes, walked for its value
    /// alone (`Check::computed`): the part is given up once its value is
    /// read, so no record of its walk is left for no rule to place,
    /// wherever it is asked.
    fn computed_value<E: From<Wrong>>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Value, E> {
        let typed = luminus_rules::Typing::computed(self, walk)?;
        let checker = self.checker();
        let value = checker.rules.value(&typed);
        checker.rules.given_up(typed);
        Ok(value?)
    }

    /// The head of a goal, read a step at a time (`Check::goal_reading`):
    /// each value met on the way is shown to `stop`, which says what it is
    /// where the reading stops there, and a function type it does not
    /// stop at is given to `open`, which gives its result or leaves it as
    /// the result. O(the steps to the head and the binders opened).
    ///
    /// # Errors
    ///
    /// What `open` and `stop` refuse, and the bound of the check.
    fn goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut luminus_rules::Opens<'_, Self, E>,
        stop: &mut luminus_rules::Stops<'_, Self, T, E>,
    ) -> Result<luminus_rules::GoalHead<T>, E> {
        use luminus_rules::{GoalHead, GoalRead};
        let mut reading = self.checker().rules.goal_reading(goal);
        loop {
            match self.checker().rules.goal_read(&mut reading)? {
                GoalRead::Waits(unknown) => return Ok(GoalHead::Waits(unknown)),
                GoalRead::Result(result) => return Ok(GoalHead::Result(result)),
                GoalRead::Meets(forced) => {
                    if let Some(said) = stop(self, forced)? {
                        return Ok(GoalHead::Stopped(said, forced));
                    }
                }
                GoalRead::FunctionType(function) => match open(self, function)? {
                    Some(opened) => reading.goes_on(opened),
                    None => return Ok(GoalHead::Result(reading.result())),
                },
            }
        }
    }

    /// One level of a walk that nests once for each level of what it
    /// reads, run on the stack the walks of the check grow
    /// (`Check::stack`), so one bound holds over the walk of a finished
    /// term and the checker's: `Limits::stack`.
    ///
    /// # Errors
    ///
    /// `Bound` where the stack may grow no more, and what `inside`
    /// refuses.
    fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        luminus_structures::deeper(self, Self::growing_stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(luminus_rules::Budget::Stack).into()))
    }
}

/// The parts of a layer above the bottom: the layer below it, which it
/// reaches by dereference, drives the rules through and marks its own
/// fields with (`mark_own`, `keep_own`, `back_own`, by its mark), and its
/// parts in work, set aside and brought back (`set_aside_own`,
/// `bring_back_own`): `layer!(Upper, below: Lower, Mark, Aside, [the
/// layers further down])`.
macro_rules! layer {
    ($upper:ident, $below:ident: $lower:ident, $mark:ty, $aside:ty, [$($further:ident),*]) => {
        impl<'s> std::ops::Deref for $upper<'s> {
            type Target = $lower<'s>;

            fn deref(&self) -> &Self::Target {
                &self.$below
            }
        }

        impl<'s> std::ops::DerefMut for $upper<'s> {
            fn deref_mut(&mut self) -> &mut Self::Target {
                &mut self.$below
            }
        }

        impl<'s> crate::state::layer::Reaches<$lower<'s>> for $upper<'s> {
            fn reach(&mut self) -> &mut $lower<'s> {
                &mut self.$below
            }
        }

        $(impl<'s> crate::state::layer::Reaches<$further<'s>> for $upper<'s> {
            fn reach(&mut self) -> &mut $further<'s> {
                crate::state::layer::Reaches::<$further<'s>>::reach(&mut self.$below)
            }
        })*

        impl<'s> luminus_rules::Driver<'s> for $upper<'s> {
            fn check(&mut self) -> &mut luminus_rules::Typing<'s> {
                luminus_rules::Driver::check(&mut self.$below)
            }
        }

        impl<'s> crate::state::layer::Layer<'s> for $upper<'s> {
            type Mark = ($mark, <$lower<'s> as crate::state::layer::Layer<'s>>::Mark);

            fn mark(&mut self) -> Self::Mark {
                let own = self.mark_own();
                (own, self.$below.mark())
            }

            fn keep(&mut self, (own, below): Self::Mark) {
                self.keep_own(own);
                self.$below.keep(below);
            }

            fn back(&mut self, (own, below): Self::Mark) {
                self.back_own(own);
                self.$below.back(below);
            }

            type Aside = ($aside, <$lower<'s> as crate::state::layer::Layer<'s>>::Aside);

            fn set_aside(&mut self, parts: crate::state::checker::Parts) -> Self::Aside {
                let own = self.set_aside_own(parts);
                (own, self.$below.set_aside(parts))
            }

            fn bring_back(&mut self, (own, below): Self::Aside) {
                self.bring_back_own(own);
                self.$below.bring_back(below);
            }

            fn growing_stack(&mut self) -> &mut luminus_structures::GrowingStack {
                self.$below.growing_stack()
            }

            fn checker(&mut self) -> &mut crate::state::checker::Checker<'s> {
                self.$below.checker()
            }
        }
    };
}

pub(crate) use layer;
