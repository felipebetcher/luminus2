# Wave 3: what is left for the wave after

Every rule of typing with parts is a value its driver advances
(`luminus_kernel/src/rules/call.rs`, whose top says the pattern). What
still takes a closure, or calls up to whoever runs the rules, is below.

## The brackets of the count

`walked_apart` (`typed.rs`), `apart`, `aside`, `in_front`, `resume`,
`computed`, `definition_walked` (`count.rs`), `found_at` and `as_at`
(`writer/search.rs`) each let the driver walk inside a position of the
log, and take the walk as a closure, `Send`. They are no rules with
premises. They are called in some twenty-five files of the elaborator,
each a line. The wave after moves the count of uses to a pass over a
finished statement, and they go with the log.

With them go what exists only so that their closure cannot hold a part
walked before its position: `Walked`, `Typed::kept`, `again_kept`,
`Walked::part`, and the marker that makes `Typed` and `Subject` not
`Send`. Once no bracket takes a closure, `take` (`Misplaced`) is the
guard, as it is for every rule now. The `.kept()` the structure test
lists goes with them.

## The questions that hand a blocked answer to the run

`Run::undecided` and `handed_on` are no longer reached from a rule. They
are reached from questions whose asker takes the answer at once:

- the elaborator's own `Check::fits`, `convert` and `convert_at_last`
  (`unify.rs`, `roles.rs`, `actions.rs`, `root_module.rs`, and the
  callers of `fits`);
- whether a lemma states a rule (`writer/rule_stands.rs`, `convert`
  twice);
- the proposer's application of values (`writer/applied.rs`, through
  `has_type_kept`), which `give_fitted`, `applied` and `tuple_at` reach.

The elaborator could ask conversion alone and go on from the pairs
itself (`unify::undecided`), as it does for a rule that waits; then
`Run::undecided`, `handed_on` and `has_type_kept` go. Whether a lemma
states a rule may solve nothing, and so be conversion alone; that needs
checking against the programs that state rules with unknowns open.

## Weighed in wave 2, for the next waves to read

- The value moves between steps by value, so the rule's state is one
  box. Owned values with no borrow keep the order in the types (a part
  from one call cannot be given to another) and let a driver keep a
  rule that waits; a state the driver holds behind `&mut`, with thin
  tokens, would cost no box but lets a token meet the wrong state.
- The elaborator answers a blocked step at once: it solves from the
  pairs and keeps what waits as a comparison, as `Run::undecided` did.
  It never keeps the rule itself waiting. A rule that cannot start
  until a type is known (a lambda against an unknown type) waits before
  its first step, as `walk.rs` keeps a step today.
- A comparison kept to wait still holds the two types whole and is
  asked whole when woken (wave 1's open item); `Waiting` hands the
  pairs too, so that can change in the driver alone.
