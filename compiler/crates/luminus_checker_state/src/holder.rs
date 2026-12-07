//! Who holds the checker. The checker's state is parts side by side: the
//! rules' check and the parts of this crate (`Checker`), and the parts
//! each crate above keeps, which the root of the checker holds
//! (`luminus_checker`, `walk/root.rs`). A function is given the part it
//! reads, or a view, a struct of `&mut` to the parts its crate reads
//! (`luminus_checker_asking`, `Asking`), which whoever holds them lends.
//!
//! **Code of a crate above.** A function below that runs code of a crate
//! above, as an attempt, a walk elsewhere or a frame around a walk, is
//! generic over the holder it is given (`HoldsChecker`), and hands the
//! code that holder back; it reaches the checker through
//! `HoldsChecker::checker`. So a crate below names no crate above, and
//! code above is run with all it holds.
//!
//! **An attempt.** A holder marks, keeps and takes back each part it
//! holds (`luminus_rules::Driver`), naming each, so a part added does not
//! compile until its holder says how it comes back. An attempt marks the
//! holder it is given, which is all its code can change. O(the parts)
//! for a mark, and O(what changed) to take it back.

use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Typed, Value, Wrong};

use crate::checker::Checker;

/// Whoever holds the checker: a view, or the root. It drives the rules,
/// lends the checker, and marks each part it holds (`Driver`). It is a
/// layer of the rules' too (`luminus_rules::Layer`), so a walk that nests
/// runs on the one stack of the check (`Nesting::nested`).
pub trait HoldsChecker<'s>: luminus_rules::Driver<'s> + luminus_rules::Layer<'s> + Sized {
    /// The rules' check and the parts of this crate.
    fn checker(&mut self) -> &mut Checker<'s>;

    /// What the parts the holder holds keep of where the walk stands
    /// that a walk elsewhere does not stand in: the parts in work
    /// (`context.rs`) where they are `Apart`, and what the walk
    /// hands the next part it walks.
    type Aside;

    /// Sets aside what the walk elsewhere does not stand in
    /// (`checker::elsewhere`). O(the parts).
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
