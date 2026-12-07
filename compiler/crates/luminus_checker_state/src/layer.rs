//! The layers of the checker. Each crate is a layer, a struct that holds
//! the layer below and the state of its own, and reaches the one below by
//! dereference, so a function of a layer is given its own layer and calls
//! the functions below as its own (`compiler/architecture.md`, The
//! checker). The bottom is the `Checker`: the rules' check and the state
//! the checker keeps over the block (`checker.rs`).
//!
//! **Code of a layer above.** A function below that runs code of a layer
//! above, as an attempt, a walk elsewhere or a level that nests, is
//! generic over the layer it is given (`CheckerLayer`), and hands the code that
//! layer back; it reaches the bottom through `CheckerLayer::checker`. So a layer
//! below names no layer above, and code above is run with all it holds.
//!
//! **One name for each.** A call on a layer takes the first method of its
//! name it can see down the chain of dereference, past one private to a
//! crate it is not in. So what every layer says of its own fields is one
//! trait (`OwnFields`), which `layer!` chains with the layer below, and
//! no layer has a method of the name of another's
//! (`luminus_tidy`, `layers.rs`).
//!
//! **An attempt.** Each layer marks, keeps and takes back its own fields
//! (`OwnFields::mark_own`, chained by `CheckerLayer::mark`), naming each field and how it comes back, so a field
//! added does not compile until its layer says; the mark of a layer is
//! its own with the mark of the layer below. An attempt marks the layer
//! it is given, which is all its code can change. O(the fields of the
//! layers) for a mark, and O(what changed) to take it back.

use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Typed, Value, Wrong};

use crate::checker::Checker;

/// A layer reaches itself and each layer below it: a function below
/// that runs code of a layer above is generic over the layer given, and
/// reaches its own through this.
pub trait Reaches<L> {
    fn reach(&mut self) -> &mut L;
}

impl<L> Reaches<L> for L {
    fn reach(&mut self) -> &mut L {
        self
    }
}

/// A layer of the checker: it drives the rules, holds the `Checker` at
/// its bottom, and marks its own state with that of the layers below.
/// It is a layer of the rules' too (`luminus_rules::Layer`), so a walk
/// that nests runs on the one stack of the check (`Nesting::nested`).
pub trait CheckerLayer<'s>: luminus_rules::Driver<'s> + luminus_rules::Layer<'s> + Sized {
    /// The bottom layer.
    fn checker(&mut self) -> &mut Checker<'s>;

    /// The bottom layer, once the walk is done.
    fn into_checker(self) -> Checker<'s>;

    /// Starts a statement with nothing in scope and nothing waiting: the
    /// layers below first, then what lives for one statement in this
    /// one (`OwnFields::statement_starts_own`).
    fn start_statement(&mut self, statement: luminus_reduced::Statement<'s>, index: u32);

    /// What the layer and those below hold of where the walk stands
    /// that a walk elsewhere does not stand in: the parts in work
    /// (`context.rs`) where they are `Apart`, and what the walk
    /// hands the next part it walks.
    type Aside;

    /// Sets aside what the walk elsewhere does not stand in
    /// (`checker::elsewhere`). O(the layers).
    fn set_aside(&mut self, parts: crate::checker::Parts) -> Self::Aside;

    /// Brings back what was set aside.
    fn bring_back(&mut self, aside: Self::Aside);

    /// The value of a part the checker computes, walked for its value
    /// alone (`Check::computed`): the part is given up once its value is
    /// read, so no record of its walk is left for no rule to place,
    /// wherever it is asked.
    // tidy(decides typing_computed): the value of a part the checker computes, the part given up
    // once read
    fn computed_value<E: From<Wrong>>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed, E>,
    ) -> Result<Value, E> {
        let typed = luminus_rules::Typing::computed(self, walk)?;
        let checker = self.checker();
        let value = checker.rules.typing().value(&typed);
        checker.rules.typing().given_up(typed);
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
    fn read_goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut luminus_rules::Opens<'_, Self, E>,
        stop: &mut luminus_rules::Stops<'_, Self, T, E>,
    ) -> Result<luminus_rules::GoalHead<T>, E> {
        use luminus_rules::{GoalHead, GoalRead};
        let mut reading = self.checker().rules.converting().goal_reading(goal);
        loop {
            match self.checker().rules.converting().goal_read(&mut reading)? {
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
}

/// The fields a layer above the bottom holds of its own: it marks them
/// as an attempt begins, keeps or takes them back by that mark, sets
/// aside and brings back its parts in work, and makes anew what lives for
/// one statement. `layer!` chains each with the layer below, so every
/// layer says these by one trait and no method of a layer is taken for
/// another's of the same name.
pub trait OwnFields<'s> {
    /// Where the fields of this layer stood as an attempt began.
    type OwnMark;
    /// The parts in work of this layer, set aside.
    type OwnAside;

    fn mark_own(&mut self) -> Self::OwnMark;
    fn keep_own(&mut self, mark: Self::OwnMark);
    fn back_own(&mut self, mark: Self::OwnMark);
    fn set_aside_own(&mut self, parts: crate::checker::Parts) -> Self::OwnAside;
    fn bring_back_own(&mut self, aside: Self::OwnAside);
    /// What lives for one statement made anew, once the layers below
    /// started it.
    fn statement_starts_own(&mut self);
}

/// The parts of a layer above the bottom: the layer below it, which it
/// reaches by dereference, drives the rules through and chains each
/// method of `CheckerLayer` with, and its own fields (`OwnFields`):
/// `layer!(Upper, below: Lower, [the layers further down])`.
#[macro_export]
macro_rules! layer {
    ($upper:ident, $below:ident: $lower:ident, [$($further:ident),*]) => {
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

        impl<'s> $crate::layer::Reaches<$lower<'s>> for $upper<'s> {
            fn reach(&mut self) -> &mut $lower<'s> {
                &mut self.$below
            }
        }

        $(impl<'s> $crate::layer::Reaches<$further<'s>> for $upper<'s> {
            fn reach(&mut self) -> &mut $further<'s> {
                $crate::layer::Reaches::<$further<'s>>::reach(&mut self.$below)
            }
        })*

        /// The layer lends the view of typing of the check below.
        impl<'s> luminus_rules::HoldsTyping<'s> for $upper<'s> {
            #[inline]
            fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
                luminus_rules::HoldsTyping::typing(&mut self.$below)
            }
        }

        /// An attempt marks this layer's own fields with those of the
        /// layers below, and ends them in the same order.
        impl<'s> luminus_rules::Driver<'s> for $upper<'s> {
            type Mark = (
                <$upper<'s> as $crate::layer::OwnFields<'s>>::OwnMark,
                <$lower<'s> as luminus_rules::Driver<'s>>::Mark,
            );

            fn before_attempt(&mut self) {
                luminus_rules::Driver::before_attempt(&mut self.$below);
            }

            fn attempt_marks(&mut self) -> Self::Mark {
                let own = $crate::layer::OwnFields::mark_own(self);
                (own, luminus_rules::Driver::attempt_marks(&mut self.$below))
            }

            fn attempt_ends(&mut self) {
                luminus_rules::Driver::attempt_ends(&mut self.$below);
            }

            fn attempt_kept(&mut self, (own, below): Self::Mark) {
                $crate::layer::OwnFields::keep_own(self, own);
                luminus_rules::Driver::attempt_kept(&mut self.$below, below);
            }

            fn attempt_given_up(&mut self, (own, below): Self::Mark) {
                $crate::layer::OwnFields::back_own(self, own);
                luminus_rules::Driver::attempt_given_up(&mut self.$below, below);
            }

            fn after_given_up(&mut self) {
                luminus_rules::Driver::after_given_up(&mut self.$below);
            }
        }

        impl<'s> luminus_rules::Layer<'s> for $upper<'s> {
            fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
                luminus_rules::Layer::steps(&mut self.$below)
            }

            fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
                luminus_rules::Layer::walk_stack(&mut self.$below)
            }
        }

        impl<'s> $crate::layer::CheckerLayer<'s> for $upper<'s> {
            fn checker(&mut self) -> &mut $crate::checker::Checker<'s> {
                self.$below.checker()
            }

            fn into_checker(self) -> $crate::checker::Checker<'s> {
                self.$below.into_checker()
            }

            fn start_statement(&mut self, statement: luminus_reduced::Statement<'s>, index: u32) {
                self.$below.start_statement(statement, index);
                $crate::layer::OwnFields::statement_starts_own(self);
            }

            type Aside = (
                <$upper<'s> as $crate::layer::OwnFields<'s>>::OwnAside,
                <$lower<'s> as $crate::layer::CheckerLayer<'s>>::Aside,
            );

            fn set_aside(&mut self, parts: $crate::checker::Parts) -> Self::Aside {
                let own = $crate::layer::OwnFields::set_aside_own(self, parts);
                (own, self.$below.set_aside(parts))
            }

            fn bring_back(&mut self, (own, below): Self::Aside) {
                $crate::layer::OwnFields::bring_back_own(self, own);
                self.$below.bring_back(below);
            }
        }
    };
}
