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

## The holes

`Machine.v` keeps each layer's equations as told and solves them all
again wherever the store is read (`store_of`, `unify`), and at the end
of every step looks at every frame for a script the store around
refutes (`step_ends`). An implementation keeps the solution instead,
and touches only what a tell binds.

- **A binding** ties a hole to another hole or to a value, which is a
  handle: nothing is copied. It is written in the layer of the group
  whose tell made it. Each hole keeps the layers that bind it, as each
  fact keeps the layers that hold it, so the binding a group sees is
  found in O(d).
- **Of two holes, the local one is bound** (`unify`), and between two
  holes of one group, the one of lower rank. A chain from a hole to its
  root crosses at most `d` groups, and inside a group it has at most
  O(log n) links, n the holes of the block. There is no path
  compression: a link compressed into an outer layer would outlive a
  failed attempt.
- **A layer is dropped, not undone.** A failed attempt drops its layer
  and its bindings with it. That is why no deunion is needed: union-find
  with backtracking costs Ω(log n / log log n) an operation for any
  pointer algorithm (Westbrook and Tarjan), and the layers avoid it at
  the price of the O(d) lookup.

| Machine | Replaced by | Cost |
|---|---|---|
| `resolve`, `walk`: where a hole leads | follow the bindings the group sees, to the root | O(d log n) |
| `unify`, `added` (a tell): solve the layer's equations again | unify the two sides into the teller's layer, rigid against rigid by head and arity. A pair of handles met once in a tell is not met again in it (a set of pairs per tell), so a value shared in the DAG is visited once (Huet) | O(the pairs of nodes the tell visits · d log n) |
| `occurs`: the occurs check of a binding | a search, from the holes of the value, of the holes their bindings reach, marked per tell | O(the holes reachable from the value · d log n) |
| `Final` of a hole: its rigid head | resolve, then read the head of the value at the root | O(d log n) |
| waking a reader of a hole's head | the reader waits on the root; a binding of the root moves its waiters to the new root, a list appended, or checks each again where the new root is rigid | O(1) a binding, O(d) a waiter checked |
| `AtLeast` of a hole: does the store entail `x ≡ v` | unify `x` with `v` without binding: entailed where nothing needs binding, refused on a clash, else waiting on the holes it would bind | O(the pairs of nodes visited · d log n) |
| the script of a frame, and `step_ends` | each binding a frame makes of a hole made outside it is listed on the holes it reads outside, and counted in the frame's `outside` count (Stability). A binding of one of those holes checks again only the script bindings listed on it: entailed, it stops counting; refused, the frame fails in that step | O(the script bindings listed on the hole · their check) a binding |
| `join_into` of the holes (`keep`) | the frame's bindings of its own holes move into the layer around; its script bindings, entailed there, are dropped | O(the bindings of the layer · d) |
| a part of a hole, read through holes of the reader's own | one hole and one binding for each node read | O(1) a node, as the tell |

A block runs on one thread, so a block's store is touched by one thread
at a time, and no tell needs to be atomic against another.

The bound on the occurs check is per tell. Across a block, it may add
up to the square of the bindings, where the holes a value reaches are
searched again at each tell. The incremental cycle detection of
Bender, Fineman, Gilbert and Tarjan bounds the whole at O(m^{3/2}) for
m bindings, if a measure shows that the plain search costs.

## What this needs of the machine

Each replacement computes what the definition it replaces computes, on
every machine the invariants allow (`../rules/Invariants.v`). The ones
that rest on an invariant:
- the read walk stops at the maker: `layers_on_way`;
- the opener and item heaps give the machine's least: `openers_apart`,
  `items_apart` (no two at one key);
- the alias of a kept group: `names_once` and `tree`.

The holes rest on one more: what every read of the store gives (a
head, a clash, an entailment, a script refused) is a function of the
multiset of equations the layers hold, whatever bindings an order of
tells left. So an implementation may keep one solution, in any order of
its bindings, in place of the equations.

## Sources

- LVars (Kuper, Turon, Krishnaswami, Newton, POPL 2014): threshold
  reads, and why a read checked again on a tell either passes or stays.
- Oz computation spaces (Schulte, PADL 2000): a space's local store,
  merged into its parent when it commits, and copied for search.
- Propagators (Radul, thesis 2009) and Constraint Handling Rules: wake
  only the waiters of what changed.
- Huet's unification over a union-find (thesis, 1976), as Knight's
  survey ("Unification: a multidisciplinary survey", 1989) gives it: a
  pair of nodes equated once, so a shared value is visited once.
- Westbrook and Tarjan, "Amortized analysis of algorithms for set union
  with backtracking" (SIAM J. Comput. 1989): Θ(log n / log log n) an
  operation for union-find with deunion, which the layers avoid.
- Conchon and Filliâtre, "A persistent union-find data structure" (ML
  2007), and "Snapshottable stores" (ICFP 2024): union-find kept across
  backtracking by rerooting, the alternative to layers where `d` grows.
- Oz computation spaces (Schulte, "Programming Constraint Services",
  2002): a space binds its local variables first, and its bindings of
  global ones are its script, entailed or refused by the space above.
- Bender, Fineman, Gilbert and Tarjan, "A new approach to incremental
  cycle detection" (TALG 2016): O(m^{3/2}) for m edges.
