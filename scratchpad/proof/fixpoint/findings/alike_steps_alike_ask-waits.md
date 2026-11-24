# `alike_steps_alike_ask`: the other state is not asked to be reached

**Statement.** `alike_steps_alike_ask` (`necessary/AlikeTaskSteps.v`),
`alike_steps_alike_by is_ask`, and so `alike_steps_alike`
(`EngineStatements.v`).

**Counterexample**, argued, not proved. Let `s1` be reached, with a task
`t` that asks a question `q` it has not asked, where `assumption L q`
is some value: the start of a block whose question assumes something of
itself is one. Let `s2` be `s1` with `t` twice. `alike s1 s2` holds:
`alike` holds tasks as each held by the other. `s1` steps `t`, which
opens a round named `0 :: name t` (`enter_rule`). From `s2`, stepping one
copy leaves the other, which nothing of `s1`'s step holds; stepping both
opens two rounds of one name, and `alike` reads the groups as a
multiset. A proof in Rocq would have to rule out every run of `s2`, which
reads the rules' programs; it is not written.

**Premise missing**, cause 1 of `../FINDINGS.md`: no state a run
reaches holds two tasks of one name (`names_owned`, `well_formed`). The
search's check of pairs compares reached states alone, so it holds the
premise on every pair. `alike_steps_alike_ask_given` takes `s2`
reached. The other verbs whose step opens a group named by its task
(`Attempt`) meet the same; a read, whose step only replaces its task,
does not: the other state steps each copy.

**Fix proposed.** `alike_steps_alike` takes its second state reached,
as `propagation_ends_alike` and the pair check do.
