//! Termination (`language/syntax.md`, Termination): a definition that
//! calls itself, alone or through a cycle of the definitions of its
//! block, ends.
//!
//! **The list.** A block states for each definition a list of measures
//! (`luminus_terms::Termination`): parameters of the definition and
//! ranks, which are numbers. A call from `f` to `g` inside one cycle is
//! smaller where the two lists, read together from the first place, come
//! to a place where `g`'s rank is lower than `f`'s, or where the argument
//! at `g`'s parameter is a piece of `f`'s parameter; at each place before
//! it the two ranks are equal, or the argument is `f`'s parameter itself.
//! The order is the lexicographic product of the order of the numbers
//! and of the order of pieces, both well founded, so no run calls
//! without end. Whoever writes the block finds the lists; the rules
//! compare each call with them and search nothing: the certificate of a
//! lexicographic order that Bulwahn, Krauss and Nipkow's
//! `lexicographic_order` finds for Isabelle ("Finding lexicographic
//! orders for termination proofs in Isabelle/HOL", 2007) and Lean's
//! `GuessLex` after it, with one measure for each function of a cycle.
//!
//! **A piece** is read off the value of the argument, so what computes to
//! a piece is one. It is: a field that a `match` or a statement that
//! takes a value apart bound out of the parameter or out of a piece; a
//! projection of the parameter or of a piece; a piece applied to
//! arguments, as `fuel.below(y, proof)`, which is smaller by the order
//! of a type whose constructors hold functions. The parameter itself
//! applied is no piece. A binding opens to its value. An argument comes
//! from one parameter at most: the walk follows what a field was taken
//! out of before the value a branch gave it.
//!
//! **A wait.** An argument that is the known `waited` applied, whose
//! `Obligations` is a parameter itself and whose signals mention no
//! parameter, is `Passed::Waited`: no piece, and what a turn that waits
//! gives (`join.rs`).
//!
//! **A turn of a server loop.** An argument that is the known
//! `progressed` applied, whose first argument, the trace at the head of
//! the turn, converts with the trace of the type of an `Effects` among
//! the parameters, is `Passed::Progressed` of that parameter: no piece,
//! and what a turn of a server loop gives (`join.rs`). It is read
//! through the casts a path of a loop's head writes on the token; nothing
//! else is.
//!
//! **Which calls.** A mention, in the declared type or the body of a
//! definition, of a definition of the block in work whose cycle is not
//! whole is logged with the definition in work, and
//! the rule of a call adds what each argument is of the parameters of
//! that definition: the binders of the function its body is, and in its
//! declared type the binders of the function type it is as written
//! (`AwaitedSignature`), which stand at the same positions.
//! `stated_termination` reads the log of a member against the lists: a
//! mention of a definition whose cycle was whole earlier is free; one of
//! its own cycle is a call that is smaller. No place is exempt for being
//! one where nothing runs: conversion computes inside a type, so
//! `f = λn. Seen(f)` and `g = λn. Seen(g)` would compare `f(0)` with
//! `g(0)` without end. Rocq's guard checker reads binder types, return
//! clauses and propositions alike (`kernel/inductive.ml`,
//! `check_one_fix`), and its types of a fixpoint, as Lean's headers
//! (`Stopping/MutualDef.lean`, `elabHeaders`), cannot name the functions;
//! Lean's structural recursion refuses a bare name anywhere in a body
//! (`Structural/BRecOn.lean`, `replaceRecApps`). Agda reads every body
//! so and leaves signatures unread (`Termination/TermCheck.hs`,
//! `termType`), whose soundness its issue 1556 leaves open. Reading a
//! declared type as a body is read takes the certificate of the lists to
//! signatures: a type is defined at a smaller stage than what reads it,
//! so a function and a lemma about it stand in one cycle.
//! The position at which a cycle was whole is the first rank of every
//! list, so what unfolds in an item was whole before the item, and
//! mentions nothing that reaches it.
//!
//! **A walk taken up later** (`log.rs`, `Later`) logs in the bodies it
//! stood in, not in those in work where it is taken up: `Later` holds
//! the innermost body and entry of a label it stood in (`Stood`), each
//! body and entry names the one it was begun inside, and the walk taken
//! up stands in that chain again (`stand_where`). A mention is then of the
//! definition whose body the walk stood in, and an argument is read
//! against that body's parameters, later where it stood inside a join
//! point. A join point or a label whose body or entry ended since stands
//! again, ended: its calls were held against its list, or its parameters
//! given what its calls gave, where it ended, so a call of it from the walk
//! is refused (`join_called`), never lost.
//!
//! Time: for a mention O(1); for a call O(its arguments, and for each
//! the depth of the piece it is); to check a call O(the shorter list).
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

pub mod arguments;
pub mod bodies;
pub mod holds;
pub mod recursion;
