# Theorem 2 for every rule: the route

`rules/Diamond.v` states the three diamonds for every rule, admitted;
`rules/DiamondTasks.v` and `rules/DiamondGroups.v` prove them for plain
rules (no round, no later stage). The route generalizes those two files
in place to every rule, so one proof stands, and the plain theorem
follows from it.

## What a task's step adds over plain rules

- a check of a later stage keeps an item (`Simple` gains the items it adds);
- a question that assumes something of itself opens a round (`Simple`
  with the round's group, its first task and the asker waiting);
- a round's rule answering what it assumed keeps the round (`Kept`), with
  tasks still inside it moving to the group around;
- a conflict drops the attempt around the task's group, past rounds
  (`attempt_of`), and a dropped trial gives its frame back what it took;
- a read sees the layers `visible` (Invariants.v), and a tell is judged
  out to the innermost round; `made_here` and `is_block` read through
  trials and rounds to the frame;
- a block's question answers once no item of it is left either.

## What a group's step adds

- open a trial: the frame's work moves into it (`rehomed`);
- choose an item;
- keep a trial (`keep`, going on where it waits) and start a round again
  (`again`);
- a round that defers takes no step; a refusal of a trial gives the frame
  back what it took.

## Order

Done, for rules where no question assumes anything of itself
(`Unrounded.v`): the task diamond (`diamond_tasks_unrounded`), with
items, later stages and trials that give their frame back.

Next:
1. The group steps (DiamondGroups.v) for the same rules: opening a trial,
   choosing an item, keeping or failing a trial.
2. Rounds: the edits `Kept` and a round opened, the layers a round keeps
   provisional (`visible`), `again`, a round that defers.
