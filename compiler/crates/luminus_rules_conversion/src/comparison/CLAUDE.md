# Comparison

Conversion: whether two values are one up to computation, run as one
machine over a stack of its own; what it leaves blocked; the
unification of indices; the levels two mentions compare.

- A difference is made in one place (`readings.rs`, `different_after`).
  A rule that answers a difference begins its reading through
  `different_since`, so a difference that met an unknown is blocked on
  it and not apart.
- A rule that compares several pairs pushes a rest and asks the next
  pair of the machine; it does not call conversion back on the stack of
  the thread, or a deep value overflows it.
- The rules that run the machine again inside a turn stay in
  `machine.rs`, beside the turn. The tidy reads a cycle of calls within
  one module only: split across modules, the cycle and its `bounded`
  marks are no longer seen.
