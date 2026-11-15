# Unit 9b: what the checker computes on a path it cannot decide

## The cause, and the structure

Two rules judge what the checker cannot follow:

- a write of a constant is judged by its value: the constant bound
  again after a `match` is computed, and a value that stops at a branch
  on a variable of the program is `StuckAt::Path` (`constant.rs`,
  `stuck_at`);
- a call of a function the checker runs is judged by its path:
  `path_decided` in `replay/closed.rs` walks the `match`es around it.

They disagree because each defines "a branch the checker cannot
decide" for itself. `stuck_at` sees a branch only on a local, so a
`match where()` on an external is `StuckAt::Call`, and since every
local it names is a constant, `stuck_only_at_constants` accepts it
(item 3, and worse than the plan says: a write there, read as a key, is
accepted). `path_decided` counts constructors, so its answer and the
value's can differ.

**What I build: one definition, the value's.** A path the checker cannot
decide is a branch whose subject the checker's computation of a
constant stops at. `stuck_at` is the one place. Every constant is
computed there already, so a write is judged where the constant it
leaves is computed: at the meeting after the part that wrote it, as
any constant is. `path_decided`, and the `Path` and `subjects` state of
`closed.rs`, are deleted.

Why the value's rule and not the path's, as the plan asks:

1. **It is the rule every constant already has.** `constant e` is
   LUS2029 where its value is stuck. LUS2034 is the case where it is
   stuck at a branch. A path rule beside it would be a second account
   of when a constant computes, which is the defect this unit is
   about.
2. **The kernel checks it from the terms alone.** The core keeps no
   write: `mutable n = .No` in a branch is a new constant bound there,
   the same term as a fresh one (`dump core`). A path rule at the
   write would need the core to say which binder a statement writes,
   a field on every bound statement that no value reads. The meeting
   is in the core already.
3. **It is relative to the binding, as Zig's is.** A constant bound and
   written inside one branch never crosses the meeting, so it is
   accepted, today and after. The text's wording ("not in a branch")
   refuses it, which no reason asks; the text changes to say so.
4. **Same answers on every program the path rule names.** Loops are
   unchanged: a constant a loop writes is a binder of its join point,
   which the kernel refuses where the turns meet.

Item 1, a write never read, is the one case with no meeting in the
core: the elaborator hands a constant out of a part only where it is
read after (`loops.rs`, `read_after`). **A written constant is always
handed out**, so its meeting is always in the core and computed there.
Cost: one field of the part's tuple and one binding per constant
written, per part.

## The items

1. A write never read: handed out always (above). LUS2034 at the part,
   naming the constant.
2. Read later, LUS2034 twice: a binder of type `constant T` is closed
   whatever its value (`values.md`, What is closed, already says so),
   so a use of it raises nothing. Its value is judged once, where it
   is bound. Today `closed.rs` derives its closed bit from its value.
3. `match where()`: in `stuck_at`, a `match` or a take on the spine
   whose subject does not compute is `StuckAt::Path`, whatever stops
   the subject (a local or a call with no equation). A call stops a
   value "only at constants" when the head that stops it is a constant,
   not when every local named anywhere in it is one.
4. A `Type` binder (no path is involved). The defect is of the same
   kind: two implementations of "chosen at compile time". The
   elaborator's `local::chooses_at_compile_time` reads only `constant`
   written on a binder, while the kernel's `Check::chooses_at_compile_time`
   also reads a sort or a family of types. So a local function with
   `T: Type` is not lifted, and a lambda with one is not LUS2018. The
   change: one predicate, the kernel's. The elaborator asks it of the
   function's type to decide a member of its own. The kernel's rule of
   a function refuses any binder chosen at compile time, not only one
   written `constant`, on a function that is not the whole value of a
   definition (`Wrong::KeyOutOfPlace`, LUS2018).
5. An or-pattern that covers every constructor is **undecided**: the
   constant after it is stuck wherever its subject is. This is the
   value's rule, not the path's. The constant after a `match` is the
   term `match x { .. }` read to its normal form, as every constant
   is, and computation opens a `match` only on a subject it knows. A
   `match` whose arms all give one value is equal to that value only
   by eta for sums (`match x { .A { v } .B { v } }` is `v`). Rocq,
   Agda and Lean leave that rule out of conversion, because deciding
   equality with it is hard (Ghani 1995; Lindley, "Extensional
   rewriting with sums", 2007). Adding it to the checker's computation
   alone would give a constant a value that conversion does not give
   the same term, and a copy is chosen by conversion of its keys. So
   "the arms agree" would be compared by a rule the rest of the
   checker lacks. The same holds of two arms that write one value, and
   of a `match` with one default arm. For every program the fix is the
   one the message gives: write the value before the `match`. In the
   core an or-pattern is a join point that each arm calls, so its arms
   meet as any arms do. Written in `values.md`, Constants that change.
6. LUS2034 for a call pointing at its last argument: gone with the
   rule (below). LUS2029 is written in four places with different data
   (`usage.rs`, `deciders.rs` for `decided::fails`, `copies.rs`,
   `elaboration.rs` for `Wrong::CopyFails`). That is why one carries
   no `call`. It becomes one function that writes LUS2029 from what
   stopped the value, and all four go through it.
7. The meetings net knows a checker call by name: gone with the rule.
   `run_in_checker` and `Place::checked` in `tests/meetings/rewrites.rs`
   are deleted.

## A call of a function the checker runs needs no decided path

`values.md` says such a call "stands on a path the checker decides
(LUS2034)". I take that sentence out. Nothing a call does outlives it:

- its binders are constants, so it writes no constant of its caller;
- its result is a value form, and the checker's memory never leaves it
  (LUS2035);
- `constant f(...)` of an ordinary function is accepted on any path
  today, and is the same computation.

No language with compile-time evaluation refuses a compile-time call
in a runtime branch (sources read at their current master):

| | A compile-time call in a runtime branch | A compile-time write that outlives the branch | Relative to the declaration |
|---|---|---|---|
| Zig | allowed | refused at the store, read or not: "store to comptime variable depends on runtime condition", note "runtime condition here" (`checkComptimeVarStore`, `runtime_index`); in a loop "cannot store to comptime variable in non-inline loop" | yes: `alloc.runtime_index < block.runtime_index` |
| C++ | allowed, always evaluated (`consteval`, [expr.const.imm]) | refused: an object whose lifetime began outside the evaluation is not modified ([expr.const.core]/2.18) | yes, to the evaluation |
| Rust | `const { }` evaluated whatever the branch (`required_consts`) | impossible: no static is writable in const eval | yes, transient places |
| D | allowed, by syntactic context | refused for mutable globals, when executed | yes, to the function evaluated |

So the one thing every language refuses is a compile-time write that
outlives a runtime branch. In Luminus that is a written constant at a
meeting, judged above. With the sentence gone, `path_decided`'s only
reader is gone, and items 6 and 7 cannot be written.

Zig reports at the store and I report at the part, the `match` or the
loop, naming the constant. The core holds no store, and the part is
what the fix moves ("write the constant before the `match`").

## What it stands on, and what changes for others

- `constant.rs` `stuck_at`, `StuckAt::Path`: changed as in item 3.
  Unit 10 (`copies.rs`) reads `stuck_at` at each copy; the meaning of
  "stuck only at constants" narrows to the head.
- `replay/closed.rs`: `path_decided`, `Path`, `subjects` deleted; a
  constant binder closed by its type. The plan lists 10, 40 and 46 as
  users of `path_decided`: none needs it once calls need no path.
- `loops.rs`: a written constant handed out always.
- `local.rs` `chooses_at_compile_time`: deleted for the kernel's.
  `typing.rs`: `KeyOutOfPlace` for any binder chosen at compile time.
  Unit 40 (lambdas) meets this.
- LUS2029: one writer (item 6).
- `language/values.md`: Constants that change (relative to the binding,
  the or-pattern), Functions the checker runs (the sentence out).
  `errors.md` row of LUS2034: a write only.

## Tests

In `tests/constants/`: `writes_errors.lus` gains the write never read,
the write read later (one error), `match where()`, and the or-pattern;
`writes.lus` the constant bound and written inside one branch;
`checker_call_path.lus` becomes `checker_call_anywhere.lus`, accepted;
`keys_errors.lus` the `Type` binder on a lambda; `keys.lus` a local
function with a `Type` binder in a nested body; a LUS2029 from a hole
the checker computes with its `call`.

Size: about 800 lines, most of them deleted.
