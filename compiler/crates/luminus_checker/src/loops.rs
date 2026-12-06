//! A `loop`, a function in a body that calls itself, and the jumps to
//! them (`language/values.md`, `loop`).
//!
//! **A loop** is a join point (`luminus_rules`, `join.rs`) bound in front
//! of its statement and called where it is written. Its binders are its
//! written variables, what it carries, and its invariants: it carries the
//! values used once around it that its body names and each local whose
//! type names one of those, a hypothesis among them, each found by the
//! local it stands for and not by its name (`luminus_checker_asking`, `heads.rs`, `Handed`), and the tokens the
//! search could take inside; its result is the tuple of the written
//! variables, its value and what it carries, which the statement in front
//! opens. The entry is a path of the loop: its invariants are found in
//! front of the statement before the body is walked, so a token one takes
//! is spent there and not carried, and the binder of each stands for what
//! the entry found (`entry_invariants`). A token a use on the path spent is asked of the search at a call
//! and at an end. A local with an address the loop writes is no written
//! variable: the value of its cell is one, erased, and the access to the
//! cell holds it (`with_cells`). An `unbounded` loop where code runs
//! carries what its thread owes with nothing owed, `Obligations(thread,
//! .Nil)` (`language/syntax.md`, May not end): an invariant with no name
//! the checker writes, of the type the search answered at the entry
//! (`owed_at_entry`), so the join point's type has the binder the rule
//! asks and each call finds it again; where no token answers, the loop is
//! written without it and the rule refuses it (LUS4018). A loop at an end
//! of another part gives that part's result only where it jumps to a loop around it; any other
//! is a value there, with a result of its own (`path_end.rs`, `hands_on`).
//!
//! A join point, a loop and a label are handed the values used once that
//! their body reads and every local whose type names one handed, with a
//! name or with none, each found by the local it stands for (`luminus_checker_asking`, `heads.rs`,
//! `Handed`; `CheckerState::standing_for`), the dependents by an index of the scope
//! (`Dependents`). A loop's exits meet as the ends of a `match` do
//! (`meetings.rs`): its result is decided once its body is walked, the
//! result of its join point an unknown under its binders that the meeting
//! solves. A loop none of whose binders takes a value used once carries no
//! token and is decided before its body. Where a value it carries has a
//! type that is a former called on arguments, those arguments are parts
//! its head decides once the body is walked (`luminus_checker_asking`, `heads.rs`): each is an
//! unknown made outside the join point (`part_unknowns`), the join point
//! has one more erased binder, after its written variables, with a field
//! for each part (`opened_tuple`), and a call is a path that waits on the
//! head (`jumped`, `turned`).
//!
//! The rule of a call of a loop reads the class of the loop's result,
//! which, with no type expected, the first exit that names nothing bound
//! inside makes (`language/syntax.md`, A loop's type). A jump walked
//! before that exit waits for it, a step that ends its path
//! (`Step::Jump`, or `Step::Turn` where the loop has a head); the call
//! at the entry comes once every exit is walked, and presses it where
//! paths meet (`call_loop_at_entry`).
//!
//! **A call that comes back.** Where nothing runs, a call of a loop that
//! is no jump is the call of its join point at the current values,
//! opened in front of its statement as the loop's result is
//! (`comes_back`): the written variables are bound to what that run left,
//! and its value is the call's. So a loop there hands out every written
//! variable, and its fuel goes down at the call as at a jump. Nothing
//! runs in an erased position or in a tracked function (`Here::kind`,
//! which is also the kind of every join point). In a tracked function the
//! loop carries tokens, so its exits meet and its head may wait; the call
//! reads the loop's result where it stands, as a step that cannot wait
//! does: the head keeps every part and is decided there
//! (`heads::decided_where_read`), and so is the meeting of the exits, over
//! the exits walked before the call (`decided_early::decided_where_read`).
//!
//! **A function in a body** whose body names `self` or its label is a join
//! point called with its binders. A join point of a loop or of such a
//! function, where the library gives a fuel, has one more binder, last,
//! its fuel (`measure.rs`).
//!
//! The parts: a loop in work (`in_work.rs`), its join point
//! (`join_point.rs`), the binders and type of the join point
//! (`signature.rs`), its entry (`entry.rs`), what it is handed of the
//! locals around it (`handed.rs`), a call of it (`calls.rs`), a jump to
//! it (`jumps.rs`), a function in a body that calls itself
//! (`local_recursion.rs`), and the decision of the parts of its head
//! (`loop_heads.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod calls;
pub(crate) mod entry;
pub(crate) mod handed;
pub(crate) mod in_work;
pub(crate) mod join_point;
pub(crate) mod jumps;
pub(crate) mod local_recursion;
pub(crate) mod loop_heads;
pub(crate) mod signature;
