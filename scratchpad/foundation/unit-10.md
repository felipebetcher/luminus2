# Unit 10: copies of keyed definitions

The set of copies a program makes, keyed by the member and the value
forms of its instance binders (keys, `Type` binders, binders of a family
of types), and what each copy owes, checked before any code is made
(`plan.md`, 10; `language/values.md`, Keys; `language/compilation.md`,
Layout, Instances, Declared functions; `architecture.md`, Constants and
keys). Unit 56 lowers the same set.

## What was read

- ECMA-335 II.9.2 (read, a transcription): the instantiation graph over
  formal parameters, a non-expanding edge where the argument is the
  parameter itself, an expanding edge where it is inside the argument,
  none for a ground argument; finite closure iff no cycle holds an
  expanding edge. Kennedy and Pierce 2007, section 5.2 (read): the same
  graph, and expansive iff infinitary for syntactic terms. Our LUS6004
  is that rule over (definition, instance binder), with calls in place
  of inheritance. .NET's AOT compiler runs the same graph over method
  calls (`GenericCycleDetection/`, Tarjan, a flagged edge inside a part)
  but only to apply a depth cutoff; we refuse.
- rustc's collector (read): a copy is a definition and its generic
  arguments, found depth first from the roots over a shared visited set;
  polymorphic recursion is caught by a recursion limit only, and an
  error inside a copy is noted "encountered while instantiating" at the
  use that chose the arguments. `cargo check` collects nothing.
- Zig (read): a copy is the generic owner and its interned comptime
  arguments (`getFuncInstance`); the body is analysed again per copy;
  comptime recursion is bounded by a branch quota. C++: a depth limit,
  and the whole chain of "required from here".
- Taken: the key of Zig and rustc (member and value forms, equal by
  shape); the static graph of ECMA in place of every limit ("a limit
  only refuses"); the report at the call that chose the values, as
  rustc's note and C++'s outermost "required from". Not taken: walking
  only from `main`. A check reports what a build would, so every
  definition that runs is a root, as rustc's eager strategy takes every
  non-generic item.

## The design

**One walk of a copy, in the kernel** (`rules/copies.rs`, new). A copy
is a member and the value forms of its instance binders. The walk reads
the member's body through its reading, as evaluation does, so it runs in
whatever check asks it and reads any block. Its environment binds each
instance binder to its value form and every other binder to a fresh
variable of its type, the type evaluated there. It asks of each node
only what a copy owes:

- a `constant` statement and the argument of a key or a `Type` binder at
  a call that is compiled compute to a value form (`constant.rs`,
  `stuck_at`); stuck, LUS2029;
- a binder that runs, held `linear` or `free` at the copy, has a layout
  (`layout.rs`); stuck, LUS6002;
- a call of a declared function: its prototype at the copy
  (`crossing.rs`, `Check::crossing`): LUS6010, LUS6013, LUS6002 for a
  binder whose layout stays stuck, LUS6008 for a binder in the program
  as declared that the copy erases; the symbol with its prototype goes
  to the table of the run (LUS6006, `luminus_cli`, `symbols_agree`);
- a `match` of more than one branch on a binder the copy erases,
  LUS6008;
- a `match` on a constant takes only its branch (decided in each copy);
- a call of a member with instance binders whose arguments are value
  forms there is a copy demanded in turn.

The walk is a loop over a work list, each copy once (a table keyed by
the copy, its key the member and the value forms read as words: equal
by shape is one copy). The types a node needs are read off binders and
declared types, never inferred: a binder's type is written on it, a
field's is its constructor's telescope at the scrutinee's type, a
callee's is its declared type or its binder's.

**Demands come from the replay of the count's log.** At a call that is
compiled (`Check::compiled_here`) whose callee has instance binders, the
rule of the call logs the call. When the replay reaches it, its
arguments are computed: where every instance argument is a value form,
the call demands that copy, at the call's place. Where one is stuck only
at constants of the definition, nothing: each copy of the definition
demands it again. So every definition that runs is a root, and the
definition itself is the copy at its own variables.

**What a copy fails is said at the demand**, in the definition the
replay is in, at the call that chose the values, with the copy and the
place inside it in the data. A demand is walked at the end of the block,
once LUS6004 is decided for the block, so a walk never meets a cycle
that grows: the block's own cycles are refused first, and every block
below was admitted.

**LUS6004.** The replay of a call of a member of the block in work, or
of a join point, adds edges from each instance binder of the caller its
argument mentions to the callee's binder: identity where the argument is
that binder, growing otherwise. At the end of the block, Tarjan's parts
(`luminus_structures/src/graph.rs`, `strongly_connected`): a growing
edge inside a part is LUS6004 at its call. O(binders + edges).

**A local function that calls itself with a key** is lifted as any
local function with a key (`local.rs`), and its `self` names the member:
a cycle of one, which the graph reads. Today it becomes a join point,
whose constant binder is LUS2034.

**LUS6002 where nothing is instance.** The replay asks the layout of the
type of each local it binds where code runs, held `linear` or `free`: a
value, nothing; stuck only at constants of the definition, nothing (each
copy asks); else LUS6002 at the bind. This covers parameters, locals,
fields and join binders with one rule.

**Stuck only at constants.** `stuck_at` now takes a call that does not
unfold as stuck only at constants where every local it names is a
constant of the definition (`is_constant`) and it names one: `size(T)`
in `bytes_view`, `wrapping_sum(a = n, b = 1)` in a keyed definition.
An external with no equation stays stuck.

**Both sides run it.** The rules are generic over the run: the
elaborator reports from the replay with its places; the kernel runs the
same replay and the same walks at admission and refuses the block.

**`[e; n]` with a key `n`** (a4.37, line 4). The `Array` node holds a
closed count today, and its value is a list literal of that count. With
a key, its value is the call of the library's `replicate` at the count
and `.Initialized(e)`, the member the block states it read through unit
23's hook (`Run::stated(Stating, block, member)`), so it computes in
each copy and converts as the list it is. The elaborator writes the node
where the count is closed in the language's sense (no variable of the
program), and an open count is LUS6002 of the local's type, not LUS2001.

**`Check::alone`** gives none for a `type` of one constructor that is
never built, as `Check::built` does (unit 4).

**A tuple or a variant after `...`** is a C struct and crosses
(`crossing.rs`, `CType::promoted`), and `tests/externals/variadic.lus`
changes with the rule.

## Mechanisms on `main` this stands on

- `luminus_kernel/src/rules/constant.rs`: `stuck_at`, `is_constant`,
  `chosen_at_compile_time`, `chooses_at_compile_time`, `keys`.
- `luminus_kernel/src/rules/count.rs` (moving to `replay.rs` with unit
  21): `Check::compiled_here`, `path_decided`, the log and its replay.
- `luminus_kernel/src/rules/layout.rs` (`Known::Layout`),
  `crossing.rs` (`Check::crossing`, `Prototype::refusals`,
  `Prototype::agrees`), `built.rs` and `matching.rs` (`Check::alone`).
- `luminus_elaborator/src/local.rs` (`function`, lifting),
  `crossing.rs`, `arrays.rs` (`repeated`); `luminus_cli/src/check.rs`
  (`symbols_agree`).
- `luminus_structures/src/graph.rs` (`strongly_connected`).

## Shapes others call

- `Check::copy(member, values) -> Copied` (`rules/copies.rs`): the walk
  of one copy and those it demands, each once; `Copied` lists the copies
  reached, each with what it failed and where, and the symbols its
  declared functions cross with. Unit 56 lowers this set; units 54 and
  55 key a record by a copy.
- The fault kinds `NoLayout` (LUS6002), `CycleGrows` (LUS6004),
  `CopyFails` (what a copy failed, said at the demand).

## Rows

- a3.48 `a3/p2/key_per_copy.lus`, and `key_stuck_at_own_key.lus`:
  stuck only at constants; the walk of `per_copy(k = .No)`.
- a3.50 `a3/p2/key_cycle.lus:5,10` and a3.51 `:19`: LUS6004, the
  lifted local.
- a7.24 `a7/m2/instance_erases.lus`: LUS6008 at the copy.
- a7.22 `a7/m2/no_layout.lus`: LUS6002 at the replay's binds.
- a4.37 `a4/m2/arrays.lus` lines 4 and 8. Line 12 is another row's.
- From unit 7: the prototype at each copy, a stuck binder there, a
  tuple or variant after `...`. From unit 4: `Check::alone`.

## Where it stands

- Landed: `stuck_at` only at constants, the lifted local, `Check::alone`,
  the variadic struct.
- Built: the walk (`rules/copies.rs`), LUS6004 (`Cycles`, read off
  `termination.rs`'s calls in a cycle; a piece of a key does not grow,
  `language/values.md` says so), the analysis `replay/compiled.rs`
  (LUS6002 at each bind, the demands), the copies walked at the end of
  the block on both sides, `Stating::Layout` with no member named. Rows
  a3.48, a3.50, a3.51, a7.24, a7.22 (but line 6) pass.
- A `type` that holds itself by value is let through (`has_layout`): row
  a7.22 line 6 moves to unit 43, with the programs that run such a type
  (decided with #494).
- Programs that held a declared `free` or `linear` type where code runs
  now hold a record of a `u64`.
- The prototype at each copy of a C function goes into the table of
  symbols of the run (LUS6006); what does not cross there is judged by
  the elaborator, which knows an instruction of the library from a C
  function (`luminus_elaborator`, `copies.rs`).
- An array repeated a count that is a program variable is LUS6002
  (a4.37, line 8). One repeated as many times as a key says is LUS9004:
  its value at a count that is no closed number needs a value form of
  its own, which is the subject of unit 30 (literals at keys); a4.37
  line 4 moves there.
- Left: a call that needs a size, which needs the table of instructions
  to say which instructions lay out which `Type` binder.
