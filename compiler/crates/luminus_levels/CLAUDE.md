# The levels

Universe levels as data (`language/theory.md`, Universes): what can be
said of them with no value, no evaluator and no check. A level is a path
of sites from the block in work: the sites of the mentions on the way,
then the site of the sort. The rules ask about levels while they type
and convert (`luminus_rules`, `level.rs`), and keep what they ask here.

It depends on `luminus_terms` and `luminus_structures`, and
`luminus_values` and `luminus_rules` depend on it. It knows no value, no instance, no
evaluator, no rule and no check: the rules name each level by its path,
and say which block the first site of a path reads
(`Keeping::mentions`). That is all it is told of the block in work, so
it reads the block in work nowhere, written or being written. It reads
the blocks read through what they state (`luminus_terms`, `Levels`).
No field is public: what holds the facts is changed only by the
functions of `Keeping`.

- `table.rs` reads what frozen blocks state, by path: the block a
  mention reads, the path a site is, the rank of a path, the levels the
  sort of a `type` comes to, and the levels under a mention a block on
  the way raised.
- `variance.rs` is where each site of a block stands, by one walk of its
  terms (`places`), and the variance of a path, which says how the
  levels at a path under two mentions made one compare (`relation`).
- `check.rs` is the edges that leave a path in a frozen block
  (`leaving`), and `check_table`, which checks the ranks a block states
  against its edges and links by lookups, with no graph and no search;
  its top says why that misses no cycle.
- `recorded.rs` is what was kept (`LevelsKept`) and how a frozen block
  states it, by the sites the frozen block keeps: a level of a `type`
  set apart is stated under the mention of its block, a level no term
  of it reaches is eliminated between the facts into it and those out
  of it, and the block of a `type` set apart states only what its own
  terms need (`Of`).
  `LevelsKept::state` states the table and checks it, so no table is
  stated unchecked.
- `facts.rs` is the facts a check keeps while it writes a block: the
  graph of the facts `lower + steps <= upper`, the links of two mentions
  made one, and the sort of each `type` as the `max` of its fields.
  `Keeping` is its interface: `fact`, `link`, `definable` and `field`
  keep, `close` closes the sorts of a `type` set apart, `mark` and
  `back` take back an attempt given up, `blamed` names the site of the
  last fact refused, and `so_far` and `end` give what was kept. Who
  finds the ranks (`Ranks`) is asked as each fact comes and reads the
  facts by a shared reference (`Facts`); it writes none. `Ranks` is
  sealed, so what it reads of `Facts` is the crate's own.
- `ranks.rs` is the `Ranks` a proposer uses, `LeastRanks`: the least
  rank of each level, raised as the facts come along every edge and link
  that leaves a level raised, with the fact that closes a cycle answered
  no. It is trusted for nothing.

Each module uses only those listed above it.

Every sum of steps goes through `up`, and the steps and the stack it may
take are given by whoever makes a `Keeping`; past them it says `Steps`
or `Stack` and accepts nothing.
