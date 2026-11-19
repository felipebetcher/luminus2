# Theorem 2 for every rule: the route

`rules/Diamond.v` states the three diamonds for every rule, admitted.
`rules/DiamondTasks.v` and `rules/DiamondGroups.v` prove them for rules
where no question assumes anything of itself (`Unrounded.v`): later
stages, items and trials are in, rounds are not. `rules/Closing.v` gives
from them `ends_alike_unrounded`. The route generalizes those two files
in place to rounds, so one proof stands.

## What a round adds to a task's step

- a question that assumes something of itself opens a round (`Simple`
  with the round's group, its first task and the asker waiting);
- a round's rule answering what it assumed keeps the round (`Kept`), with
  tasks still inside it moving to the group around;
- a conflict drops the attempt around the task's group, past rounds
  (`attempt_of`);
- a read sees the layers a round keeps provisional (`visible`,
  Invariants.v), and a tell is judged out to the innermost round;
  `made_here` and `is_block` read through rounds to the frame.

## What a round adds to a group's step

- start a round again (`again`);
- a round that defers takes no step (`deferring`).
