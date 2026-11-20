# How the machine runs fast

`../Machine.v` says what each step does, and finds what it needs by
looking at everything: a group by scanning the groups, whether a group is
stable by scanning every task, a read by joining every layer on the
chain. This is how an implementation does the same steps at the cost of
what each step reads or writes. Each row is a definition of the machine
and what replaces its scan; the result of every step is the machine's.
The implementation is tested against the machine on the search's
programs (`../search/`), the same verdicts and the same end states.

`d` is how deep groups nest inside one block (attempts, trials, rounds):
a handful in practice. Nothing below costs the number of tasks, groups,
facts or blocks of the whole run.

## The parts

- **Groups** live in an arena and are known by a handle. Each holds its
  up, its kind, its layer (a map from fact to value), the holes it made,
  its main answer and where its body ended, its tasks, its waiter, its
  items, its openers, and the counters of "Stability". A group's name
  (the place its body starts at) is kept only to order choices.
  `find_group` is a lookup by handle: O(1).
- **Tasks** are known by a handle and hold their group's handle. A task
  is runnable, blocked on one fact, or waiting to open a trial; the
  runnable ones are in one queue, any order (the order theorems say the
  ending does not follow it).
- **A fact's maker**: a hole knows the group that made it (one maker:
  `one_maker`); a block's facts are made by its try and its group.
- **Waits**: each fact has the list of tasks blocked on it.

## Steps and their cost

| Machine | Replaced by | Cost |
|---|---|---|
| `held` (a read): join the layers on the chain, leaving out those a round keeps provisional | walk up from the reader to the fact's maker, joining the layers met, and keep only those above the highest round crossed before the maker; a layer holds a fact only on its way to its maker (`layers_on_way`), so nothing above the maker is read | O(d) |
| `told_in` (a tell): judge against the layers up to the innermost round, then join into the group's layer | the same walk, cut at the first round; one map update | O(d) |
| waking: a blocked task steps once the store answers it | a tell of a fact looks at that fact's waiters only, and checks each one's read again (a threshold: it passes or stays) | O(d) per waiter of the fact |
| `stable`, `settled` (scan every task inside the group, and every group inside it) | counters kept in each group, see "Stability"; a group is put on the ready queue when its counters say settled | O(d) per change of a task's state |
| `choose`: the least item of the attempt | each attempt keeps its items (its own and its rounds') in a heap by stage, then place | O(log n) per item, n the attempt's items |
| openers: the least task waiting to open a trial | a heap per attempt by place, then group | O(log n) |
| `reads_whole`, `to_freeze`, `answered` (scan every task for a reader of a fact read whole) | a task waiting to read a fact whole is listed, as it is counted, on each group from its own out to the fact's maker that is told the fact on its line to its frame, but rounds; a group reads its list, pruned as it is read | O(d) to list a reader; O(the group's readers) to freeze |
| `moved_frozen` (every frozen fact, at every state) | each fact keeps the groups that froze it; after a step, the facts whose layer it changed, and at a round kept those told inside it, are checked against them | O(the freezes of the fact · d) per changed layer of a frozen fact; nothing otherwise |
| `stuck_inside`, `waited` (refuse a stuck group) | a walk of the group refused | its size, which is dropped anyway |
| `keep`: join the layer into the group around, move what is inside there | join each fact of the layer (O(d) each, the fact's tell); move the tasks and groups by making the kept group an alias of the group around (a union-find forward), and add its counters to the group around's | O(size of the layer · d) + O(1) |
| `cleared`, `drop`, `again` | remove the subtree, from its handle | its size, which is thrown away |
| `attempted` with a trial: set aside what is in the frame | the frame's contents are persistent maps and lists, so setting them aside is keeping a pointer, and giving them back on failure is restoring it (Oz copies a space for search; this copies nothing until something changes) | O(1), then O(changes) |
| `resume`: the waiter goes on | the waiter is on the group, not in a list to search | O(1) |
| `gone`, `has_left`: a block has left | a flag per block | O(1) |
| `made_here`, `made_around`, `made_inside` | the fact's maker against the teller's frame: an ancestor test on handles, by the walk | O(d) |
| `conductor`, `enabled`, `run` | the runnable queue and the ready queue of settled groups; a step takes any element | O(1) per step taken |

## Stability

A group `g` is stable where nothing inside it can step and every task
blocked inside it waits on a fact made inside its frame, on a fact of a
block that has left, or on a name (`stable_in`). Each group keeps two
counts over what is inside it:
- `runnable`: tasks inside that can step;
- `outside`: tasks inside blocked on a fact neither made inside the
  group's frame, nor of a block that has left, nor a name.

`g` is stable where both are zero. When a task changes state (it
steps, blocks, wakes or goes), the walk from its group up to Root
updates both counts: for `outside`, a wait counts for the groups below
the frame that contains the fact's maker, and stops counting from there
up. When a block leaves, its facts' waiters stop counting as `outside`
everywhere: a walk per waiter, once. A group also keeps how many groups
inside it are stable and not deferring; it is settled where it is
stable and that count is zero, and it goes on the ready queue then.
Each change is O(d).

## What this needs of the machine

Nothing changes in `Machine.v`: each replacement computes what the
definition it replaces computes, on every machine the invariants allow
(`../rules/Invariants.v`). The ones that rest on an invariant:
- the read walk stops at the maker: `layers_on_way`;
- the opener and item heaps give the machine's least: `openers_apart`,
  `items_apart` (no two at one key);
- the alias of a kept group: `names_once` and `tree`.

## Sources

- LVars (Kuper, Turon, Krishnaswami, Newton, POPL 2014): threshold
  reads, and why a read checked again on a tell either passes or stays.
- Oz computation spaces (Schulte, PADL 2000): a space's local store,
  merged into its parent when it commits, and copied for search.
- Propagators (Radul, thesis 2009) and Constraint Handling Rules: wake
  only the waiters of what changed.
