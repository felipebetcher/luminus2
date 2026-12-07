# The askers

The readers and askers of the rules, over the state
(`luminus_checker_state`) and what it says (`luminus_checker_report`):
each question the checker asks the rules and what it reads of their
answers, the heads of loops, the table of instances and the hypotheses
of the scope. What they keep over the block is one part (`AskingKept`),
whose fields are private to this crate and changed through its methods;
a function that reads it with the checker is given the view of both
(`Asking`), which whoever holds them lends (`HoldsAsking`).

What is written about a module is in the `//!` header of its file.
