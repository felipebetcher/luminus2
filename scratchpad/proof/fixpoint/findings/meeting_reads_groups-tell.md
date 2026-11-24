# `meeting_reads_groups` reads the mode

- Statement: `meeting_reads_groups` (fixpoint/Meeting.v).
- Counterexample: `meeting_reads_groups_fails`
  (fixpoint/lemmas/FoundationsCounterexamples.v). Root alone, one state
  explaining and one running, the same groups: a tell of `0 = 0` at Root
  adds the equality to Root's layer explaining, for where it comes from,
  and leaves the running state as it is.
- Cause: 5, a premise missing. The two states must run in one mode. The
  search's check builds its second state in the first's mode, and every
  use compares a state with the state of its items, both running.
- Fix proposed: the premise `mode_of s1 = mode_of s2`, as
  `meeting_reads_groups_given` (fixpoint/Meeting.v), proved. The engine
  does not change.
